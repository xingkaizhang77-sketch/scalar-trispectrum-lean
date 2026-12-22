module
public import MWZ.OrderRoute
/-! Contract only the hard line of the earlier half. The ordering
condition remains inside the integration, with its exact branch sign. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {i j : Vec} (hj : 0 < mag j)
  (q y a b : Bool) {t : ℝ}

lemma regularKernel (ht : t ∈ Icc w.a w.b) :
    ContinuousOn (fun x => kernel p.m a x b t) (Dyson.conformal w).domain := by
  have c : Continuous (fun x : ℝ => (![x,t] : Times 2)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have h := (reg w p.m false ![a,b] 0 1).comp c.continuousOn
    (show MapsTo (fun x : ℝ => (![x,t] : Times 2)) (Dyson.conformal w).domain (box w 2) from by
      intro x hx i _
      fin_cases i
      · exact hx
      · exact ht)
  apply h.congr
  intro x _
  simp only [Function.comp_apply,Split.ordered,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact (change_order p.m false a b x t).symm

def single (i : Vec) (a b : Bool) (x t : ℝ) :=
  ins p .current a x * Window.external i true a x * kernel p.m a x b t

def nest (i j : Vec) (q y a c b : Bool) (t : ℝ) (x r : ℝ) :=
  Split.mixed p i j q y ![a,c] ![x,r] * kernel p.m a x b t

include hj in
lemma integrand (ht : t ∈ Icc w.a w.b) (c : Bool) (i : Vec) :
    ContinuousOn (fun x : Times 2 => nest p i j q y a c b t (x 0) (x 1)) (box w 2) := by
  have k := (regularKernel w p a b ht).comp (continuous_apply (A := fun _ : Fin 2 => ℝ) 0).continuousOn
    (show MapsTo (fun x : Times 2 => x 0) (box w 2) (Dyson.conformal w).domain from
      fun _ hx => hx 0 (mem_univ _))
  apply ((mix_reg w p i j hj q y ![a,c]).mul k).congr
  intro x _
  have e : (![x 0,x 1] : Times 2) = x := by funext d;fin_cases d <;> rfl
  dsimp only
  rw [nest,e]
  rfl

lemma oneLeg (c : Bool) (i : Vec) (t x : ℝ) :
    (∫ r, nest p i j q y a c b t x r ∂window w) =
      single p i a b x t * inner w p j q y a c x := by
  unfold Split.inner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [nest,Split.mixed,single,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

include hj in
lemma outer (ht : t ∈ Icc w.a w.b) (c : Bool) (i : Vec) :
    Integrable (fun x => single p i a b x t * inner w p j q y a c x) (window w) := by
  let f := Function.uncurry (nest p i j q y a c b t)
  have h := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => window w)
  have k : Integrable f ((window w).prod (window w)) :=
    (h.integrable_comp_emb (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp
      (on_box (integrand w p hj q y a b ht c i))
  exact k.integral_prod_left.congr (Filter.Eventually.of_forall fun x => oneLeg w p q y a b c i t x)

lemma inner_pair (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) :
    (∑ c : Bool, ∫ x, Split.mixed p i j q y ![a,c] x * kernel p.m a (x 0) b t ∂base (window w) 2) =
      I * MWZ.sign a * multiplier p * ∫ x in w.a..w.b, kernel p.m a x b t * Split.test w p hj q y a x := by
  have d (c : Bool) :
      (∫ x, Split.mixed p i j q y ![a,c] x * kernel p.m a (x 0) b t ∂base (window w) 2) =
      ∫ x, single p i a b x t * inner w p j q y a c x ∂window w := by
    have r := two w _ (integrand w p hj q y a b ht c i)
    simp_rw [oneLeg] at r
    apply Eq.trans _ r
    apply integral_congr_ae
    filter_upwards with x
    have h : (![x 0,x 1] : Times 2) = x := by funext e;fin_cases e <;> rfl
    rw [nest,h]
  rw [Fintype.sum_bool,d,d,← integral_add (outer w p hj q y a b ht true i)
    (outer w p hj q y a b ht false i)]
  rw [show window w = (Dyson.conformal w).measure by rfl,Dyson.Chart.integral _
    (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from ht.1.trans ht.2),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  change x ∈ uIcc w.a w.b at hx
  rw [uIcc_of_le (ht.1.trans ht.2)] at hx
  have hn := hx.2.trans_lt w.hb
  have h := Dyson.slope_eq (fun _ => mag i) (i := 0) (eq.symm ▸ hj) a hn
  dsimp only
  rw [← mul_add,contracted w p hj q y a hx]
  change (-1/(x:ℂ))^4 * _ = _
  simp only [single,ins,Window.factor,Window.external,ite_true,h,multiplier,Split.test]
  rw [eq]
  field_simp [ofReal_ne_zero.mpr hn.ne]

theorem contract (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) :
    act w p.m (Split.mixed p i j q y) 0 b t =
      I * multiplier p * ∑ a : Bool, MWZ.sign a *
        ∫ x in w.a..w.b, kernel p.m a x b t * Split.test w p hj q y a x := by
  simp only [act,Late.split2,Matrix.cons_val_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_pair w p hj q y a b ht eq]
  ring
end MWZ.Order
