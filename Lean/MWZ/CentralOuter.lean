module
public import MWZ.CentralArm
/-! Push the second hard-line convolution through a general continuous
test at the outer central time. In particular this test can be a tail
integral of the other fully mixed arm. -/
open Complex Set MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (q b : Bool)
  (F : Bool → Wave) (hF : ∀ b, Reg (F b)) (hw : w.a ≤ w.b)

include hw in
lemma simple (x : Option Bool) :
    against w (Split.direct p i j q x) 0 F =
      ∑ b, total w (fun t => body w p i j q b (.inl x) t * F b t) := by
  rw [against,Late.splitSigns]
  simp only [Late.emptySigns]
  refine Finset.sum_congr rfl fun a _ => ?_
  let f := fun t => Split.direct p i j q x ![a] ![t] * F a t
  trans ∫ t, f t ∂window w
  · rw [← one w f]
    apply integral_congr_ae
    filter_upwards with t
    have h : (![t 0] : Times 1) = t := by funext d; fin_cases d; rfl
    simp only [f,h]
    rfl
  · rw [show window w = (Dyson.conformal w).measure by rfl,
      Dyson.Chart.integral _ (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from hw)]
    apply intervalIntegral.integral_congr
    intro t _
    exact (mul_assoc (scale4 t) (Split.direct p i j q x ![a] ![t]) (F a t)).symm

def pairTest (i j : Vec) (q y b a : Bool) (F : Bool → Wave) (x r : ℝ) :=
  Split.mixed p i j q y ![b,a] ![x,r] * F b x

variable (hj : 0 < mag j) (y a : Bool)
include hF hj in
lemma regular_pair (i : Vec) :
    ContinuousOn (fun t : Times 2 => pairTest p i j q y b a F (t 0) (t 1)) (box w 2) := by
  have e (t : Times 2) : (![t 0,t 1] : Times 2) = t := by funext d; fin_cases d <;> rfl
  simp only [pairTest,e]
  exact (mix_reg w p i j hj q y ![b,a]).mul
    ((hF b).comp (continuous_apply _).continuousOn
      (fun _ ht => (Dyson.conformal w).negative _ (ht 0 (mem_univ _))))

def pairBody (i j : Vec) (q y b a : Bool) (F : Bool → Wave) (t : ℝ) :=
  ins p .current b t * Window.external i true b t * F b t * inner w p j q y b a t

lemma integrateAt (i j : Vec) (t : ℝ) :
    (∫ r, pairTest p i j q y b a F t r ∂window w) = pairBody w p i j q y b a F t := by
  unfold pairBody Split.inner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [pairTest,Split.mixed,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

include hF hj in
lemma pairInt (i : Vec) : Integrable (pairBody w p i j q y b a F) (window w) := by
  have h := measurePreserving_piFinTwo (α := fun _ : Fin 2 => ℝ) (fun _ => window w)
  have k : Integrable (Function.uncurry (pairTest p i j q y b a F)) ((window w).prod (window w)) :=
    (h.integrable_comp_emb (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp
      (on_box (regular_pair w p q b F hF hj y a i))
  exact k.integral_prod_left.congr (Filter.Eventually.of_forall fun x =>
    integrateAt w p q b F y a i j x)

include hF hj in
lemma pairValue (i : Vec) :
    (∫ t, Split.mixed p i j q y ![b,a] t * F b (t 0) ∂base (window w) 2) =
    ∫ x, pairBody w p i j q y b a F x ∂window w := by
  have r := two w _ (regular_pair w p q b F hF hj y a i)
  simp_rw [integrateAt] at r
  refine Eq.trans ?_ r
  apply integral_congr_ae
  filter_upwards with t
  have e : (![t 0,t 1] : Times 2) = t := by funext d;fin_cases d <;> rfl
  rw [pairTest,e]

include hF hj hw in
lemma pairEvaluate (eq : mag i = mag j) :
    against w (Split.mixed p i j q y) 0 F =
      ∑ b, total w (fun t => sourceAt w p j q y b t * F b t) := by
  rw [against,Late.split2]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fintype.sum_bool,Matrix.cons_val_zero,pairValue w p q c F hF hj y]
  rw [← integral_add (pairInt w p q c F hF hj y true i) (pairInt w p q c F hF hj y false i),
      show window w = (Dyson.conformal w).measure by rfl,
      Dyson.Chart.integral _ (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from hw)]
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc w.a w.b at ht
  rw [uIcc_of_le hw] at ht
  have hn := ht.2.trans_lt w.hb
  have h := Dyson.slope_eq (fun _ => mag i) (i := 0) (eq.symm ▸ hj) c hn
  change (-1/(t:ℂ))^4 * (pairBody w p i j q y c true F t + pairBody w p i j q y c false F t) = _
  rw [pairBody,pairBody,← mul_add,contracted w p hj q y c ht]
  simp only [sourceAt,dite_eq_left hj,Split.test,ins,factor,Window.external,ite_true,h,multiplier]
  rw [eq]
  field_simp [ofReal_ne_zero.mpr hn.ne]

include hF hj hw in
theorem contract_outer (eq : mag i = mag j) (x : Tag) :
    outsideTag w p i j q x F =
      ∑ b, total w (fun t => body w p i j q b x t * F b t) := by
  rcases x with z|⟨_|_,r⟩
  · exact simple w p q F hw z
  · exact pairEvaluate w p q F hF hw hj r eq
  · exact pairEvaluate w p q F hF hw (eq.symm ▸ hj) r eq.symm
end MWZ.Central
