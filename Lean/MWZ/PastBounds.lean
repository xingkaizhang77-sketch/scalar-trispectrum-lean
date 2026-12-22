module
public import MWZ.PastIBP
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past.Early
open MWZ.Spectrum
variable {β e z t : ℝ} {f : Wave} (A : Early β f)
def cost := (4*A.M + A.N)*A.C
lemma scale {Z : ℂ} {c : ℝ} (h : 1≤t) (g : ‖Z‖ ≤ c/t^2) :
    ‖Z*f t‖ ≤ (c*A.C)*t^(β-2) := by
  have ht : 0<t := by linarith
  rw [norm_mul]
  apply (mul_le_mul g (A.bound t h) (norm_nonneg _) ((norm_nonneg _).trans g)).trans
  rw [Real.rpow_sub ht,Real.rpow_two]
  exact le_of_eq (by ring)

lemma corr_le (he : 0≤e) (hz : 0≤z) (h : 1≤t) :
    ‖A.corr e z t‖ ≤ A.cost*t^(β-2) := by
  have ht : 0<t := by linarith
  have i := A.U_bound h (bnd he hz ht.le (by decide : 0≤2)) (bnd he hz ht.le (by decide))
  rw [cost,add_mul,add_mul,corr]
  apply (norm_sub_le _ _).trans
  rw [← div_mul_eq_mul_div (A.V e z t), norm_mul (A.U _ _ _),mul_assoc (4*A.M)]
  refine add_le_add (mul_le_mul i (A.rem t h) (norm_nonneg _) ((norm_nonneg _).trans i))
    (A.scale h ?_)
  rw [norm_div,norm_pow,norm_real,Real.norm_of_nonneg ht.le]
  exact div_le_div_of_nonneg_right (A.V_bound he hz ht.le) (sq_nonneg _)

lemma low (he : 0≤e) (hz : 0≤z) :
    ‖A.primitive e z (max z 1)‖ ≤
      (4*A.M*A.C + (4/‖A.d‖^2)*A.C)*(max z 1)^(β-1) := by
  rw [add_mul]
  have i := A.Mpos
  have j := A.c
  rcases le_total z 1 with h|h
  · rw [max_eq_right h,Real.one_rpow,mul_one,mul_one,primitive,norm_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have b := A.bound 1 le_rfl
    rw [Real.one_rpow,mul_one] at b
    exact mul_le_mul (A.U_bound le_rfl (bnd he hz zero_le_one (by decide)) (bnd he hz zero_le_one
      (by decide))) b (norm_nonneg _) (by positivity)
  · have hz' : 0<z := by linarith
    rw [max_eq_left h]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [primitive,norm_mul,U,at_diag,zero_mul,mul_zero,add_zero,zero_sub,norm_div,norm_neg,
      norm_div,norm_real,Real.norm_of_nonneg hz,norm_pow]
    apply (mul_le_mul (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (bnd he hz hz (by decide : 1≤2)) hz) (sq_nonneg _)) (A.bound z h)
      (norm_nonneg _) (by positivity)).trans
    rw [Real.rpow_sub hz',Real.rpow_one]
    exact le_of_eq (by ring)

lemma high (he : 0<e) (hz : 0≤z) :
    Tendsto (A.primitive e z) atTop (𝓝 0) := by
  have k : β-2 < 0 := by linarith [A.order]
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr k)).const_mul (12/e^2*A.M*A.C)
  rw [neg_neg,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have p : 0<t := by linarith
  apply A.scale ht
  rw [mul_div_right_comm]
  exact A.U_bound ht (tail he hz p (by decide)) (tail he hz p (by decide))
end MWZ.Past.Early
