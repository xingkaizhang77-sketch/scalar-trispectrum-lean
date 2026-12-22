module
public import MWZ.CutLeg
/-! Contract the exact hard line. Keep the current vertex's contour
index open, including when the two Wightman weights differ. -/
open Complex MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} {x : ℝ}

def freq (q : Bool) := if q then p.l else -p.l
def srcCoef (q y : Bool) := Window.charge q (if y then
    -2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ) else -I*p.α/(p.Λ:ℂ))

def source (r : ℝ) (q y b : Bool) : Wave :=
  srcCoef p q y • (Bulk.power (ix (freq p q)) *
    (if y then vel (Dyson.leg r b).v else (Dyson.leg r b).f))

lemma regular (r : ℝ) (q y b : Bool) : Bulk.Reg (source p r q y b) := by
  apply ContinuousOn.const_smul
  apply (show Bulk.Reg (Bulk.power (ix (freq p q))) from
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt).mul
  split
  · exact cvel (Dyson.leg r b).cv
  · exact (Dyson.leg r b).cf

lemma osc_signed (q : Bool) (hx : x < 0) :
    Window.charge q (Modes.osc p.l (-x)) = Bulk.power (ix (freq p q)) x := by
  cases q
  · simp only [Window.charge,freq,Bool.false_eq_true,ite_false,← Link.phase_eq _ _ hx]
    simp [Modes.osc,ix,← exp_conj]
  · exact Link.phase_eq _ _ hx

lemma as_source (hj : 0 < mag j) (q y b : Bool) (hx : x < 0) :
    ins p (.mixing q y) b x * Window.external j y b x =
      MWZ.sign b * (I*source p (mag j) q y b x) := by
  have h := Dyson.external_eq (fun _ => mag j) (i := 0) hj b x
  have v := Dyson.slope_eq (fun _ => mag j) (i := 0) hj b hx
  cases y <;> simp only [ins,factor,Window.external,source,srcCoef,h,v,vel,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,ite_false,ite_true,← osc_signed p q hx]
  all_goals cases q <;> simp [Window.charge] <;> ring

def vacuumAt (hj : 0 < mag j) := vacuum hj (m := p.m) (Action.mu_pos p.principal).ne'

def hard (hj : 0 < mag j) (q y a : Bool) :
    Sol (mag j) (Δ p.m) (source p (mag j) q y a) :=
  let F := source p (mag j) q y
  let L := (vacuumAt p hj).kernel
  let W := w.window 0 p.m
  W.solve (if a then Bulk.forward W L (F false) else Bulk.backward W L (F true))
    (F a) (regular p _ _ _ _)

def inner (j : Vec) (q y a b : Bool) (x : ℝ) :=
  ∫ t, ins p (.mixing q y) b t * Window.external j y b t *
    prop p j ![a,b] ![x,t] 0 1 ∂window w

theorem contracted (hj : 0 < mag j) (q y a : Bool) (hx : x ∈ Icc w.a w.b) :
    inner w p j q y a true x + inner w p j q y a false x =
      (hard w p hj q y a).f x := by
  have e (b : Bool) : inner w p j q y a b x =
      MWZ.sign b * Dyson.insertion w (vacuumAt p hj) a b x (source p (mag j) q y b) := by
    unfold inner Dyson.insertion
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(Dyson.conformal w).support] with t ht
    rw [as_source (x := t) p hj q y b ((Dyson.conformal w).negative t ht)]
    change _ * MWZ.line x t a b _ = _
    rw [mul_comm (MWZ.line x t a b _),mul_assoc (MWZ.sign b) (I * _)]
    rfl
  rw [e,e,show MWZ.sign true = 1 by rfl,show MWZ.sign false = -1 by rfl,
    one_mul,neg_one_mul,← sub_eq_add_neg]
  have h := Dyson.contour_solve w (vacuumAt p hj) 0 hx (regular p (mag j) q y true)
    (regular p (mag j) q y false)
  cases a
  · exact h.2
  · exact h.1

def multiplier := -2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ)
def outside (i : Vec) (a : Bool) (v : ℝ) (x : ℝ) :=
  ins p .current a x * Window.external i true a x * Bulk.power (Δ v) x

lemma nested (hj : 0 < mag j) (i : Vec) (q y a b : Bool) (v : ℝ) :
    moment w (mixed p i j q y) 0 v ![a,b] =
    ∫ x, outside p i a v x * inner w p j q y a b x ∂window w := by
  have h := (mix_reg w p i j hj q y ![a,b]).mul (power_reg w v 0)
  let f (x t : ℝ) := mixed p i j q y ![a,b] ![x,t] * Bulk.power (Δ v) x
  have hf : ContinuousOn (fun t : Times 2 => f (t 0) (t 1)) (box w 2) := by
    exact h
  refine (two w f hf).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  unfold inner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change ins p .current a x * ins p (.mixing q y) b t * Window.external i true a x *
    Window.external j y b t * prop p j ![a,b] ![x,t] 0 1 * Bulk.power (Δ v) x = _
  unfold outside
  ring

lemma outer_int (hj : 0 < mag j) (i : Vec) (q y a b : Bool) (v : ℝ) :
    Integrable (fun x => outside p i a v x * inner w p j q y a b x) (window w) := by
  let f (z : ℝ × ℝ) := mixed p i j q y ![a,b] ![z.1,z.2] * Bulk.power (Δ v) z.1
  have h := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => window w)
  have k : Integrable f ((window w).prod (window w)) :=
    (h.integrable_comp_emb (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp
      (on_box ((mix_reg w p i j hj q y ![a,b]).mul (power_reg w v 0)))
  apply k.integral_prod_left.congr
  filter_upwards with x
  unfold inner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change ins p .current a x * ins p (.mixing q y) b t * Window.external i true a x *
    Window.external j y b t * prop p j ![a,b] ![x,t] 0 1 * Bulk.power (Δ v) x = _
  unfold outside
  ring

def pairMoment (i j : Vec) (q y a : Bool) (v : ℝ) :=
  moment w (mixed p i j q y) 0 v ![a,true] + moment w (mixed p i j q y) 0 v ![a,false]

theorem ordered_line (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j)
    (q y a : Bool) (v : ℝ) :
    pairMoment w p i j q y a v = I * MWZ.sign a * multiplier p *
      ∫ x in w.a..w.b, lhs (Bulk.power (Δ v)) (Dyson.leg (mag j) a).v
        (hard w p hj q y a).f x := by
  rw [pairMoment,nested w p hj,nested w p hj,← integral_add (outer_int w p hj _ _ _ _ _ _)
    (outer_int w p hj _ _ _ _ _ _)]
  rw [show window w = (Dyson.conformal w).measure by rfl,Dyson.Chart.integral _
    (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from hw),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  change x ∈ uIcc w.a w.b at hx
  rw [uIcc_of_le hw] at hx
  have hn := hx.2.trans_lt w.hb
  have h := Dyson.slope_eq (fun _ => mag i) (i := 0) (eq.symm ▸ hj) a hn
  dsimp only
  rw [← mul_add,contracted w p hj q y a hx]
  change (-1/(x:ℂ))^4 * _ = _
  simp only [outside,ins,factor,Window.external,ite_true,h,multiplier,lhs]
  rw [eq]
  field_simp [ofReal_ne_zero.mpr hn.ne]
end MWZ.Window.Split
