module
public import MWZ.OrdersTwo
/-! One common switching function for the late-tail comparison.
Two positive switches eliminate every switch-independent subtraction,
including the logarithmic reference. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

def Change (W : ℝ → Wave) (e : ℝ) : Wave := fun t => W e t - W 1 t
def tail (W : ℝ → Wave) (e r : ℝ) := ∫ t in r..0, Change W e t
def D (e x : ℝ) := Real.exp (-(e*x)) * (1+e*x)

lemma D_eq (e x : ℝ) : damping e x = ↑(D e x) := by
  simp [damping,D,neg_mul]

lemma low {e x : ℝ} (he : 0≤e) (le : e≤1) (hx : 0≤x) :
    1 - x^2 ≤ D e x ∧ D e x ≤ 1 := by
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(e*x)))
      (show (0:ℝ)≤1+e*x by positivity)
    have d : (e*x)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hx le) 2
    nlinarith [show D e x=Real.exp (-(e*x)) * (1+e*x) from rfl]
  · unfold D
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
    exact Real.add_one_le_exp _

lemma D_gap {x : ℝ} (hx : 0≤x) (hu : x≤1) :
    x^2 ≤ Real.exp 2 * (D 1 x-D 2 x) := by
  have a : Real.exp (-(2*x))*x^2 ≤ D 1 x - D 2 x := by
    unfold D
    rw [one_mul,show -x= -(2*x)+x by ring,Real.exp_add, mul_assoc,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (by linarith : 0≤1+x)]
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos 2).le
  rw [← mul_assoc,← Real.exp_add] at b
  apply le_trans _ b
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))

structure Test (W : ℝ → Wave) : Prop where
  damp : ∀ e t : ℝ, t<0 → W e t = damping e (-t) * W 0 t
  localInt : ∀ e, 0<e → Local (W e)
  diff : IntegrableOn (fun t => W 1 t-W 2 t) (Ioo (-1:ℝ) 0)

variable {W : ℝ → Wave} (h : Test W)
include h
lemma Test.dom {e : ℝ} (he : 0≤e) (u : e≤1) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 0) :
    ‖Change W e t‖ ≤ Real.exp 2 * ‖W 1 t - W 2 t‖ := by
  have a := neg_pos.mpr ht.2
  have b := low he u a.le
  have c := low zero_le_one le_rfl a.le
  rw [Change,h.damp e t ht.2,h.damp 1 t ht.2,h.damp 2 t ht.2,←sub_mul,←sub_mul,
    norm_mul,norm_mul,D_eq,D_eq,D_eq,←ofReal_sub,←ofReal_sub,norm_real,norm_real,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine le_trans (b := (-t)^2) (abs_le.mpr ⟨by linarith,by linarith⟩) ?_
  exact (D_gap a.le (by linarith [ht.1])).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)

lemma Test.meas (e : ℝ) : AEStronglyMeasurable (Change W e)
    (volume.restrict (Ioo (-1:ℝ) 0)) := by
  have b : AEStronglyMeasurable (fun t : ℝ => (damping e (-t)-damping 1 (-t))/
      (damping 1 (-t)-damping 2 (-t))) (volume.restrict (Ioo (-1:ℝ) 0)) := by
    unfold damping
    exact Measurable.aestronglyMeasurable (by fun_prop)
  apply (b.mul h.diff.1).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have n : damping 1 (-t)-damping 2 (-t) ≠ 0 := by
    rw [D_eq,D_eq,←ofReal_sub]
    apply ofReal_ne_zero.mpr
    intro eq
    have j := D_gap (neg_pos.mpr ht.2).le (by linarith [ht.1])
    rw [eq,mul_zero] at j
    nlinarith [ht.2]
  simp only [Pi.mul_apply,Change,h.damp 1 _ ht.2,h.damp 2 _ ht.2,h.damp e _ ht.2]
  field_simp

lemma Test.int {e : ℝ} (he : 0≤e) (u : e≤1) {r : ℝ} (hr : r ∈ Ioo (-1:ℝ) 0) :
    IntervalIntegrable (Change W e) volume r 0 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2.le]
  apply IntegrableOn.mono_set _ (Ioo_subset_Ioo hr.1.le le_rfl)
  apply (h.diff.norm.const_mul (Real.exp 2)).mono' (h.meas _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using h.dom he u hx

lemma Test.shrink {e : ℝ} (he : 0≤e) (u : e≤1) :
    Tendsto (tail W e) future (𝓝 0) := by
  have a : (-1/2:ℝ) < 0 := by norm_num
  have i := h.int he u (show (-1/2:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num)
  have w := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1/2:ℝ))
    (b₂ := 0) (a := (0:ℝ)) (f := Change W e) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right a.le,min_eq_right a.le] using i)).tendsto
  have t := (w.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT a))).neg
  rw [intervalIntegral.integral_same,neg_zero] at t
  exact t.congr fun _ => (intervalIntegral.integral_symm ..).symm

lemma Test.release {r : ℝ} (hr : r∈Ioo (-1:ℝ) 0) :
    Tendsto (fun e => tail W e r) pos0 (𝓝 (tail W 0 r)) := by
  unfold tail
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp 2 * ‖W 1 t-W 2 t‖)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he using
      (intervalIntegrable_iff.mp (h.int he.1.le he.2.le hr)).1
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    filter_upwards [show ∀ᵐ t : ℝ, t≠0 from ae_iff.mpr (by simp)]
      with t ht u
    rw [uIoc_of_le hr.2.le] at u
    exact h.dom he.1.le he.2.le ⟨hr.1.trans u.1,u.2.lt_of_ne ht⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2.le]
    exact IntegrableOn.mono_set (h.diff.norm.const_mul _) (Ioo_subset_Ioo hr.1.le le_rfl)
  · filter_upwards [show ∀ᵐ t : ℝ, t≠0 from ae_iff.mpr (by simp)] with t ht u
    rw [uIoc_of_le hr.2.le] at u
    have j := u.2.lt_of_ne ht
    have c : Continuous (fun e => damping e (-t) * W 0 t - W 1 t) := by unfold damping;fun_prop
    rw [show Change W 0 t = damping 0 (-t) * W 0 t - W 1 t from congrArg (· - W 1 t) (h.damp 0 t j)]
    apply (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr
    intro e
    rw [Change, h.damp e _ j]

end MWZ.Orders
