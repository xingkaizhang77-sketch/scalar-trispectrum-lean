module
public import MWZ.MomentLoss
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

open MWZ.Moment (diff diff_sub)
variable {A d l x h : ℝ} {n : ℕ} {f : ℝ → ℂ}

lemma spread (hl : 0≤l) (b : ∀ e, l≤e → ‖f e‖≤A) (n : ℕ) :
    ∀ e, l≤e → ‖diff l f n e‖≤2^n*A := by
  induction n with
  | zero => simpa only [diff,pow_zero,one_mul] using b
  | succ n ih =>
    intro e u
    rw [diff,pow_succ',mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ih _ u) (ih _ (u.trans (le_add_of_nonneg_right hl))))

/-- Replace the zero sample by the higher difference and samples
at strictly positive damping. No bound on an individual SK branch
at the final surface is needed. -/
lemma recover (hl : 0≤l) (b : ∀ e, l≤e → ‖f e‖≤A)
    (c : ‖diff l f n 0‖≤A) : ‖f 0‖≤2^n*A := by
  suffices ∀ m : ℕ, ‖f 0‖ ≤ ‖diff l f m 0‖ + (2^m-1)*A by
    apply (this n).trans
    linarith
  intro m
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [diff,zero_add,pow_succ]
    have s := spread hl b m _ le_rfl
    have t := norm_sub_norm_le (diff l f m 0) (diff l f m l)
    linarith

def probe (x : ℝ) := x ^ ((1:ℝ)/496)
def rate (h x : ℝ) := h⁻¹^33 * x^((1:ℝ)/16)

lemma power (hx : 0<x) : (probe x)^5983 = x^12 * x^((1:ℝ)/16) := by
  rw [probe,← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast x 12,← Real.rpow_add hx]
  norm_num

lemma growth (hh : 0<h) (hu : h≤1) (hx : 0<x) {y : ℝ} (hy : x/2≤y) :
    (h*y)⁻¹^12 * (probe x)^5983 ≤ 2^12 * rate h x := by
  have j := half_pos hx
  have jy := j.trans_le hy
  rw [power hx,rate]
  calc
    _ ≤ (h*(x/2))⁻¹^12 * (x^12 * x^((1:ℝ)/16)) := by gcongr
    _ = 2^12 * (h⁻¹^12 * x^((1:ℝ)/16)) := by field_simp
    _ ≤ _ := by
      have := (one_le_inv₀ hh).mpr hu
      gcongr
      norm_num

end MWZ.Rim
