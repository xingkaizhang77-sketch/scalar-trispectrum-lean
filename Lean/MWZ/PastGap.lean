module
public import MWZ.PastMixed
/-! On either ordered region write T for the larger positive look-back
time, Z for the smaller. The two comparison kernels agree at T=Z. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Spectrum

def part (a b t : ℝ) (j : ℕ) := ((-(a:ℂ))*t)^j * exp (-(a:ℂ)*t - b)
def D (e z t : ℝ) (j : ℕ) := part e (e*z) t j - part (2*e) 0 t j

lemma at_diag (e z : ℝ) : D e z z 0 = 0 := by
  simp only [D,part,pow_zero,one_mul,ofReal_mul,ofReal_ofNat,ofReal_zero]
  ring_nf

lemma at_zero (z t : ℝ) (j : ℕ) : D 0 z t j = 0 := by simp [D]
lemma cont_t (e z : ℝ) (j : ℕ) : Continuous (fun t => D e z t j) := by unfold D part;fun_prop

lemma part_bound {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (j i : ℕ) :
    (a*t)^i * ‖part a b t j‖ ≤ ↑(i+j).factorial := by
  have h := Real.pow_div_factorial_le_exp (a*t) (mul_nonneg ha ht) (i+j)
  rw [div_le_iff₀ (by positivity)] at h
  simp only [part,norm_mul,norm_pow,norm_neg,norm_real,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg ht,norm_exp,sub_re,mul_re,neg_re,ofReal_re,ofReal_im,
    mul_zero,sub_zero]
  rw [← mul_assoc,← pow_add,neg_mul,sub_eq_add_neg,Real.exp_add,Real.exp_neg,← mul_assoc]
  apply (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
  exact h

lemma D_bound {e z t : ℝ} (he : 0≤e) (hz : 0≤z) (ht : 0≤t) (j i : ℕ) :
    (e*t)^i * ‖D e z t j‖ ≤ 2*↑(i+j).factorial := by
  unfold D
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
  rw [mul_add,two_mul (↑(i+j).factorial:ℝ)]
  apply add_le_add (part_bound he (mul_nonneg he hz) ht j i)
  apply le_trans _ (part_bound (a:=2*e) (b:=0) (by positivity) le_rfl ht j i)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by nlinarith : e*t ≤ 2*e*t) _) (norm_nonneg _)

lemma bnd {e z t : ℝ} (he : 0≤e) (hz : 0≤z) (ht : 0≤t) {j : ℕ} (hj : j≤2) :
    ‖D e z t j‖ ≤ 4 := by
  have a := D_bound he hz ht j 0
  interval_cases j <;> norm_num [Nat.factorial] at a ⊢ <;> linarith

lemma tail {e z t : ℝ} (he : 0<e) (hz : 0≤z) (ht : 0<t) {j : ℕ} (hj : j≤1) :
    ‖D e z t j‖ ≤ (12/e^2) / t^2 := by
  rw [← div_mul_eq_div_div,le_div_iff₀ (by positivity)]
  have a := D_bound he.le hz ht.le j 2
  rw [mul_pow,mul_comm _ ‖_‖] at a
  interval_cases j <;> norm_num [Nat.factorial] at a <;> linarith

lemma deriv0 (e z : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x => D e z x 0) (D e z t 1/t) t := by
  have h (a b : ℝ) := (((dreal t).const_mul (-(a:ℂ))).sub_const (b:ℂ)).cexp
  simp only [D,part,pow_zero,one_mul,pow_one]
  apply ((h e (e*z)).sub (h (2*e) 0)).congr_deriv
  have := ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma deriv1 (e z : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x => D e z x 1) ((D e z t 1 + D e z t 2)/t) t := by
  have h (a b : ℝ) := ((dreal t).const_mul (-(a:ℂ))).mul
    (((dreal t).const_mul (-(a:ℂ))).sub_const (b:ℂ)).cexp
  simp only [D,part,pow_one]
  apply ((h e (e*z)).sub (h (2*e) 0)).congr_deriv
  have := ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring
end MWZ.Past
