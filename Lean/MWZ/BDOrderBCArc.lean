module
public import MWZ.BDOrderBCAlgebra
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}


/-- The outer arc has angular width O(exp(-x)) in the effective
region. This gain is needed for the derivative mixing. -/
lemma arcNorm {C k : ℝ} (df : Differentiable ℂ F) (hc : 0≤C) (hk : 0<k)
    (p : 0<θ) (h : ∀ y ∈ Icc (0:ℝ) θ,
      ‖F (pt a x y)‖ ≤ C * Real.exp (x/2 - k*Real.exp x*y)) :
    ‖prim F (pt a x θ) - prim F x‖ ≤ C/k * Real.exp (-(x/2)) := by
  rw [←pt_zero a x,←vertical df]
  let f : ℝ → ℝ := fun y => C * Real.exp (x/2-k*Real.exp x*y)
  apply (intervalIntegral.norm_integral_le_of_norm_le (g:=f) p.le ?_
    (Continuous.intervalIntegrable (by unfold f;fun_prop) _ _)).trans
  · let P : ℝ → ℝ := fun y => -(f y/(k * Real.exp x))
    have j (y : ℝ) : HasDerivAt P (f y) y := by
      apply ((((((hasDerivAt_id' y).const_mul (k*Real.exp x)).const_sub
        (x/2)).exp.const_mul C).div_const (k*Real.exp x)).neg).congr_deriv
      simp only [f]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => j y) (Continuous.intervalIntegrable (by unfold f;fun_prop) _ _)]
    have e : P 0 = -(C/k * Real.exp (-(x/2))) := by
      simp only [P,f,mul_zero,Real.exp_zero,show -(x/2)=x/2-x by ring,Real.exp_sub]
      ring
    rw [e,sub_neg_eq_add,add_le_iff_nonpos_left]
    dsimp [P,f]
    apply neg_nonpos.mpr
    positivity
  apply Eventually.of_forall
  intro y hy
  rw [norm_mul,show ‖tangent a‖=1 by cases a <;> simp [tangent],one_mul]
  exact h y ⟨hy.1.le,hy.2⟩

lemma arcFinish {C k : ℝ} (df : Differentiable ℂ F) (hc : 0≤C) (hk : 0<k)
    (p : 0<θ) (j : θ≤1) (h : ∀ x, 0≤x → ∀ y ∈ Icc (0:ℝ) θ,
      ‖F (pt a x y)‖ ≤ C * Real.exp (x/2 - k*Real.exp x*y)) :
    Tendsto (fun x : ℝ => prim F x) atTop (𝓝 (bd a F)) := by
  have fall : Falls a F θ C (1/2) (-k) := by
    intro x hx y hy
    apply (h x hx y hy).trans
    rw [show C+1/2*x+-k*Real.exp x*y=C+(x/2-k*Real.exp x*y) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C]) (Real.exp_pos _).le
  obtain ⟨_,b⟩ := fall.bound (neg_lt_zero.mpr hk) p le_rfl
  have v : Tendsto (fun x : ℝ => prim F (pt a x θ) - prim F x) atTop (𝓝 0) := by
    have z := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).const_mul (C/k)
    rw [mul_zero] at z
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using arcNorm df hc hk p (h x hx)
  rw [fall.endpoint df (neg_lt_zero.mpr hk) j p]
  simpa using ((flight df b).2.1.sub v)

def poly (A B D : ℂ) (z : ℂ) := A+B*eta z+D*eta z*eta z
lemma polyGrade (a : Bool) (A B D : ℂ) : Grade a (poly A B D) 0 := by
  have j := ((etaBound a).scale D).mul (etaBound a)
  rw [zero_add] at j
  exact ((fixed a A).add ((etaBound a).scale B)).add j

lemma polyNorm (A B D : ℂ) (a : Bool) (hx : 0≤x) (y : ℝ) :
    ‖poly A B D (pt a x y)‖ ≤ (‖A‖+‖B‖+‖D‖) * (Real.exp x)^2 := by
  have h := Real.one_le_exp hx
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,eta,norm_neg,norm_exp,pt_re]
  have k : 1 ≤ (Real.exp x)^2 := one_le_pow₀ h
  have l : Real.exp x ≤ (Real.exp x)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left k (norm_nonneg A),mul_le_mul_of_nonneg_left l (norm_nonneg B)]

variable {k t : ℝ} {p : Model}
def mixA (k : ℝ) := I*extNorm k
def mixB (k : ℝ) (a : Bool) := I*(I*k*Dyson.branchSign a)*extNorm k
def mixD (p : Model) (k : ℝ) :=
  2*(1-(p.c:ℂ))*p.l*χ 1 p.l p.m*(k:ℂ)^2*extNorm k

def soft (p : Model) (k : ℝ) (a : Bool) (z : ℂ) :=
  exp (ix (-p.l)*z) * poly (mixA k) (mixB k a) (mixD p k) z * planeWave a k z

lemma soft_lift (p : Model) (a : Bool) (hk : 0<k) :
    Lift a (-k) (External.both p k a) (soft p k a) := by
  constructor
  · have j := ((timePower a (ix (-p.l))).mul
      (polyGrade a (mixA k) (mixB k a) (mixD p k))).mul (plane_bound hk a)
    rw [zero_add,zero_add] at j
    exact j
  intro x hx
  simp only [soft,poly,planeWave,edge_eta hx,mixA,mixB,mixD,External.both,SoftRetarded.total,
    SoftRetarded.source,Bulk.external,vel,light,plane]
  rw [Bulk.power,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'),LogPlane.edge,
    ← ofReal_log (neg_pos.mpr hx).le,mul_comm (ix _)]
  ring
end MWZ.BDOrderBC
