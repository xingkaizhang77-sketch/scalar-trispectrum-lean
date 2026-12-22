module
public import MWZ.CommonSourceTaylor
public import MWZ.CommonBCExact
/-! An explicit two-power density at the late endpoint of the inner convolution. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.FiniteCollapsed Clock.BD.Schlafli

def peak (p : Model) (k : ℝ) (a : Bool) (y : ℝ) : ℂ :=
  (if a then 1 else I) * Split.psi k p.m a y

def profile (p : Model) (k : ℝ) (a : Bool) (y : ℝ) : ℂ :=
  ∑ u : Bool, -((if a then 1 else I)*Split.amp k p.m a u*C p) * Bulk.power (z p u-1) y

lemma profile_eq (p : Model) {k y : ℝ} (hk : 0<k) (a : Bool) (hy : y<0) :
    profile p k a y = peak p k a y * (C p * Bulk.power (ix (-p.l)) y * (y:ℂ)^3) / (y:ℂ)^4 := by
  have yn := ofReal_ne_zero.mpr hy.ne
  have pn := ofReal_ne_zero.mpr (neg_pos.mpr hy).ne'
  rw [profile,peak,Split.power_decompose hk hy,Finset.mul_sum,Finset.sum_mul,
      Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [z,Bulk.power,cpow_sub _ _ pn,cpow_one,cpow_add _ _ pn,ofReal_neg]
  simp only [Bulk.power,ofReal_neg]
  field_simp

private lemma power_int {z : ℂ} (hz : 0<z.re) {b : ℝ} (hb : b<0) :
    IntervalIntegrable (Bulk.power z) volume b 0 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb.le]
  intro t ht
  have tg : 0 ≤ ((↑(-t) : ℂ)).re := by rw [ofReal_re]; exact neg_nonneg.mpr ht.2
  exact ((continuousAt_cpow_const_of_re_pos (Or.inl tg) hz).comp (f:=fun y:ℝ => (↑(-y):ℂ))
    (show ContinuousAt (fun y:ℝ => (↑(-y):ℂ)) t by fun_prop)).continuousWithinAt

private lemma pow_sub_pos (p : Model) (u : Bool) : 0 < (z p u-1).re := by
  rw [sub_re,z_re,one_re];norm_num

lemma profile_int (p : Model) (k : ℝ) (a : Bool) {b : ℝ} (hb : b<0) :
    IntervalIntegrable (profile p k a) volume b 0 := by
  unfold profile
  simp only [Fintype.sum_bool]
  exact ((power_int (pow_sub_pos p true) hb).const_mul _).add
    ((power_int (pow_sub_pos p false) hb).const_mul _)

lemma profile_integral (p : Model) (k : ℝ) (a : Bool) (b : ℝ) (hb : b<0) :
    (∫ y in b..0, profile p k a y) = mainTail p k a b := by
  unfold mainTail profile
  rw [intervalIntegral.integral_finsetSum (fun u _ => (power_int (pow_sub_pos p u) hb).const_mul (-((if a then 1 else I)*Split.amp k p.m a u*C p)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have re : -1 < (z p u-1).re := (neg_lt_zero.mpr one_pos).trans (pow_sub_pos p u)
  rw [intervalIntegral.integral_const_mul]
  unfold Bulk.power
  rw [intervalIntegral.integral_comp_neg (fun y : ℝ => (y:ℂ)^(z p u-1)),
    neg_zero,integral_cpow (.inl re),sub_add_cancel,ofReal_zero,
    zero_cpow (z_ne p u),sub_zero]
  ring

lemma mode_bounds (p : Model) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ (k : ℝ), 0<k → ∀ (a : Bool) (y : ℝ), y<0 →
      ‖pastMode p k a y‖ ≤ (-y)^((3:ℝ)/2)*A ∧
      ‖pastMode p k a y - peak p k a y‖ ≤ (-y)^((3:ℝ)/2)*(D*(k*(-y))^2) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,a⟩ := global_bound hm
  obtain ⟨D,hD,d⟩ := Late.global_quad hm
  refine ⟨A,D,hA,hD,fun k hk b y hy => ?_⟩
  have ry := neg_pos.mpr hy
  have r := mul_pos hk ry
  have pow : ‖Bulk.power (3/2) y‖ = (-y)^((3:ℝ)/2) := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos ry]
    norm_num
  have x : ‖pastMode p k b y‖ = ‖BD.Schlafli.mode k p.m y‖ := by
    cases b <;> simp [pastMode]
  have w : ‖pastMode p k b y - peak p k b y‖ = ‖BD.Schlafli.mode k p.m y - approxMode k p.m y‖ := by
    cases b
    · simp only [pastMode,peak,Split.psi,Bool.false_eq_true,ite_false,← mul_sub,
        ←map_sub,norm_mul,norm_I,one_mul,norm_conj]
    · simp [pastMode,peak,Split.psi]
  rw [x,w,BD.Schlafli.mode,approxMode,←mul_sub,norm_mul,norm_mul,pow,neg_mul,←mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (a _ r).1 (by positivity),
    mul_le_mul_of_nonneg_left (d _ r) (by positivity)⟩
end MWZ.CommonBC
