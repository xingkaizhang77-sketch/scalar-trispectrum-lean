module
public import MWZ.ExchangeChargedResidue
public import MWZ.ExchangeModeFree
public import MWZ.ExchangeCarrierPhysical

/-! Both signs of the actual Bunch–Davies heavy propagator have the
required Wronskian and path regularity. No derivatives of a limiting
hard triangle are assumed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
open Clock.Bulk.SoftRetarded (power_scaled)
open Clock.BD.Schlafli (dmode)
variable {p : Model} {r t : ℝ} {a : Bool} {h : ℝ → ℝ}

def dleft (p : Model) (a : Bool) (r x : ℝ) :=
  if a then dmode r p.m x else -(I * conj (dmode r p.m x))
def dright (p : Model) (a : Bool) (r x : ℝ) :=
  if a then I * conj (dmode r p.m x) else dmode r p.m x

lemma free_pair (p : Model) (a : Bool) (hr : 0<r) :
    Free r (Δ p.m) (leftMode p a r) (dleft p a r) ∧
    Free r (Δ p.m) (rightMode p a r) (dright p a r) ∧
    ∀ x : ℝ, x<0 → dleft p a r x * rightMode p a r x -
      dright p a r x * leftMode p a r x = (x:ℂ)^2 := by
  let v : Vacuum r p.m := BD.Schlafli.vacuum hr (Action.mu_pos p.principal).ne'
  cases a
  · refine ⟨⟨fun x hx => (v.negative.d x hx).neg,?_⟩,v.free,?_⟩
    · intro x hx
      apply ((v.negative.dd x hx).neg).congr_deriv
      change -((2*x*v.dv x - _ * v.v x)/(x:ℂ)^2) = (2*x*(-v.dv x) - _ * (-v.v x))/(x:ℂ)^2
      ring
    intro x hx
    change -v.dv x * v.u x - v.du x * -v.v x = _
    rw [← v.wronskian x hx];ring
  exact ⟨v.free,v.negative,v.wronskian⟩

lemma free_deriv {D k : ℂ} {U V : Wave} (h : Free k D U V) : Free k D U (deriv U) := by
  refine ⟨fun x hx => (h.d x hx).differentiableAt.hasDerivAt,?_⟩
  intro x hx
  rw [(h.d x hx).deriv]
  exact (h.dd x hx).congr_of_eventuallyEq
    ((eventually_lt_nhds hx).mono fun _ ht => (h.d _ ht).deriv)

lemma unit_mode (p : Model) (hr : 0<r) (ht : t<0) :
    BD.Schlafli.mode r p.m t = BD.Schlafli.mode 1 p.m (r*t)/SoftRetarded.scale r := by
  have i : SoftRetarded.scale r ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hr.ne'))
  rw [BD.Schlafli.mode,BD.Schlafli.mode,power_scaled hr ht,neg_one_mul,neg_mul,eq_div_iff i]
  unfold SoftRetarded.scale;ring

lemma unit_slope (p : Model) (hr : 0<r) (ht : t<0) :
    dmode r p.m t = (r:ℂ)*dmode 1 p.m (r*t)/SoftRetarded.scale r := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  have d := (((BD.Schlafli.free zero_lt_one hm).d _ (mul_neg_of_pos_of_neg hr ht)).scomp t
    ((hasDerivAt_id' t).const_mul r)).div_const (SoftRetarded.scale r)
  apply ((BD.Schlafli.free hr hm).d t ht).unique
  simpa only [real_smul,mul_one] using! d.congr_of_eventuallyEq
    ((eventually_lt_nhds ht).mono fun _ hx => unit_mode p hr hx)

lemma changes (p : Model) (a : Bool) (hr : 0<r) (ht : t<0) :
    ContinuousAt (fun y => leftMode p a y t) r ∧
    ContinuousAt (fun y => rightMode p a y t) r ∧
    ContinuousAt (fun y => dleft p a y t) r ∧
    ContinuousAt (fun y => dright p a y t) r := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  have i : SoftRetarded.scale r ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hr.ne'))
  have b : ContinuousAt SoftRetarded.scale r :=
    ((hasDerivAt_id' (r:ℂ)).cpow_const (c := 3/2)
      (ofReal_mem_slitPlane.mpr hr)).continuousAt.comp continuous_ofReal.continuousAt
  have m := Attach.mode_cont hm hr ht
  have d : ContinuousAt (fun y => dmode y p.m t) r := by
    apply (ContinuousAt.div (f:=fun y : ℝ => (y:ℂ)*dmode 1 p.m (y*t))
      (continuous_ofReal.continuousAt.mul
        (((BD.Schlafli.free zero_lt_one hm).dd _ (mul_neg_of_pos_of_neg hr ht)).continuousAt.comp
          (f:=fun y => y*t) (continuousAt_id.mul continuousAt_const))) b i).congr
    filter_upwards [lt_mem_nhds hr] with y hy using (unit_slope p hy ht).symm
  cases a <;> simp only [dleft,dright,leftMode,rightMode,ite_true,Bool.false_eq_true,ite_false]
  all_goals exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩
lemma moving_free (p : Model) (a : Bool) (ph : ∀ q, 0<h q)
    (dh : Tendsto h pos0 (𝓝 (h 0))) :
    ∃ C : ℝ, Ready (fun q => leftMode p a (h q)) (fun q => rightMode p a (h q))
      (fun q => ↑(h q)) (Δ p.m) C := by
  obtain ⟨C,c,r⟩ := BD.Schlafli.global_bound (show p.m ≠ 0 from (Action.mu_pos p.principal).ne')
  have size (q x : ℝ) (hx : x<0) :
      ‖BD.Schlafli.mode (h q) p.m x‖ ≤ C * (-x)^((3/2):ℝ) := by
    rw [BD.Schlafli.mode,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx),
      show (3/2:ℂ).re=3/2 by norm_num,mul_comm]
    exact mul_le_mul_of_nonneg_right (r _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (ph q)) hx)).1
      (Real.rpow_nonneg (neg_pos.mpr hx).le _)
  have j q := free_pair p a (ph q)
  have der (q x : ℝ) (hx : x<0) := ((j q).1.d x hx).deriv
  have dvr (q x : ℝ) (hx : x<0) := ((j q).2.1.d x hx).deriv
  refine ⟨C,⟨⟨?_,?_⟩,⟨?_,?_⟩,continuous_ofReal.continuousAt.tendsto.comp dh,?_⟩,
    ⟨fun q => free_deriv (j q).1,?_⟩,⟨fun q => free_deriv (j q).2.1,?_⟩⟩
  · intro q
    refine ⟨fun x hx => ((j q).1.d _ hx).continuousAt.continuousWithinAt,c,fun x hx => ?_⟩
    cases a <;> simpa [leftMode] using size q x (neg hx)
  · exact fun _ hx => (changes p a (ph 0) (neg hx)).1.tendsto.comp dh
  · intro q
    refine ⟨fun x hx => ((j q).2.1.d _ hx).continuousAt.continuousWithinAt,c,fun x hx => ?_⟩
    cases a <;> simpa [rightMode] using size q x (neg hx)
  · exact fun _ hx => (changes p a (ph 0) (neg hx)).2.1.tendsto.comp dh
  · intro q x hx
    rw [der q x hx,dvr q x hx]
    exact (j q).2.2 x hx
  · simp only [der _ (-1) neg_one_lt_zero]
    exact (changes p a (ph 0) neg_one_lt_zero).2.2.1.tendsto.comp dh
  · simp only [dvr _ (-1) neg_one_lt_zero]
    exact (changes p a (ph 0) neg_one_lt_zero).2.2.2.tendsto.comp dh

end MWZ.ExchangeCharged
