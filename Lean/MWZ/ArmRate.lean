module
public import MWZ.ArmPrinted
/-! Absolute asymptotics, including the subleading exponential sector. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

open Clock.Paper MWZ.Spectrum
variable {l m k r Λ α c : ℝ}
lemma scaled_extra (α c : ℝ) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (ne : l ≠ m) :
    Tendsto (fun n : ℝ => n^2 * ‖extra α Λ c (n*l) (n*m) (-(n*m))‖ /
      Clock.decay (n*m)) atTop (𝓝 (Real.sqrt (rateValue α Λ c l m (-m)))) := by
  have a := (residue_rate α c hΛ hl hm ne (Or.inr (rfl : -m= -m))).sqrt
  rw [neg_neg,(AppendixC.gaps hl hm).1] at a
  apply a.congr
  intro n
  simp only [mul_neg,normSq_eq_norm_sq]
  have b : 0 < Clock.decay (n*m) := Real.exp_pos _
  rw [show n^4 = (n^2)^2 by ring,← mul_pow,← div_pow,Real.sqrt_sq (by positivity)]

lemma high_rate (α c : ℝ) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (ne : l ≠ m)
    (hk : 0<k) (hr : 0<r) :
    Tendsto (fun n : ℝ => n^2 * ‖high α Λ c (n*l) (n*m) k r‖ /
      Clock.decay (n*m)) atTop
      (𝓝 (2*envelope k r * Real.sqrt (rateValue α Λ c l m (-m)))) := by
  have e : 0 < envelope k r := by unfold envelope; positivity
  have x := (scaled_extra α c hΛ hl hm ne).const_mul (2*envelope k r)
  have y := (printed_high α c hΛ hl hm ne hk hr).norm
  rw [norm_zero] at y
  have z := x.sub y
  have w := x.add y
  rw [sub_zero] at z
  rw [add_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z w
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have b : 0 < Clock.decay (n*m) := Real.exp_pos _
    let P := AppendixA.plus (AppendixA.prefactor α Λ (n*m) k k r r) c (n*l) (n*m)
    let Q := finite α Λ c (n*l) (n*m) k r (-(n*m))
    have v : 2*envelope k r * (n^2 * ‖extra α Λ c (n*l) (n*m) (-(n*m))‖ / Clock.decay (n*m)) =
        n^2 * ‖Q‖ / Clock.decay (n*m) := by
      simp only [Q,finite,norm_mul,norm_conj,norm_ofNat,norm_real,Real.norm_of_nonneg e.le];ring
    rw [v,norm_div,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hn.le,norm_real,
      Real.norm_of_nonneg b.le]
  · rw [← sub_div,← mul_sub]
    apply div_le_div_of_nonneg_right _ b.le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
    rw [high,norm_sub_rev]
    exact norm_sub_norm_le Q P
  · rw [← add_div,← mul_add]
    apply div_le_div_of_nonneg_right _ b.le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
    rw [high,norm_sub_rev]
    exact norm_sub_le Q P

lemma rate_positive (ha : α ≠ 0) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (ne : l ≠ m)
    (hc : 0<c) (hn : c<1) (hv : Clock.V (↑(1-c:ℝ)) (ix l) (ix m) ≠ 0) :
    0 < rateValue α Λ c l m (-m) := by
  have a := sub_pos.mpr hn
  have b : l-m ≠ 0 := sub_ne_zero.mpr ne
  have d : 0 < normSq (Clock.V (↑(1-c:ℝ)) (ix l) (ix m)) :=
    (normSq_pos.mpr hv)
  rw [rateValue,neg_neg,BD.G,neg_sq]
  refine mul_pos ?_ (mul_pos (mul_pos ?_ d) ?_)
  · positivity
  · positivity
  · positivity
end MWZ.Arm
