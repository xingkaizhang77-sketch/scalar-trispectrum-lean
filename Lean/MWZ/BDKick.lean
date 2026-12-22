module
public import MWZ.BDOriginal
import all Clock.CommonLate
/-! A mixing endpoint contributes a homogeneous mode times the momentum
of the light leg. These data are bounded on the entire sampling window. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (V : Vacuum r m)
theorem field_bound (hm : m ≠ 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x : ℝ, x < 0 → ‖V.u x/(x:ℂ)‖ ≤ N := by
  have f := V.field.norm.eventually (gt_mem_nhds (show ‖incomingNorm r‖ < ‖incomingNorm r‖+1 by linarith))
  obtain ⟨y,hy⟩ := eventually_atBot.1 f
  obtain ⟨B,b,h⟩ := (free_control V.free hm (-1)).1
  have c : ContinuousOn (fun x : ℝ => V.u x/(x:ℂ)) (Icc y (-1)) := by
    intro x hx
    have hn : x < 0 := lt_of_le_of_lt hx.2 (by norm_num)
    exact ((V.free.d _ hn).continuousAt.div continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr hn.ne)).continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨max B (max A (‖incomingNorm r‖+1)),le_max_of_le_left b,fun x hx => ?_⟩
  rcases le_total (-1) x with t|t
  · apply le_max_of_le_left
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_neg hx,div_le_iff₀ (neg_pos.mpr hx)]
    apply (h x t hx).trans
    apply mul_le_mul_of_nonneg_left _ b
    apply (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩)
    nlinarith [mul_le_mul_of_nonneg_left (show -x ≤ 1 by linarith) (sq_nonneg (-x))]
  apply le_max_of_le_right
  rcases le_total y x with u|u
  · exact le_max_of_le_left (hA x ⟨u,t⟩)
  apply le_max_of_le_right
  have j := hy x u
  simp [ix,norm_exp] at j
  simpa [norm_div] using j.le

def impulse (r : ℝ) (s : Sign) (u : Wave) (x : ℝ) := u x * kick P r s x
lemma impulse_cont {u du : Wave} (hu : InIn.Free r (Δ m) u du) (s : Sign) :
    ContinuousOn (impulse P r s u) (Iio 0) := by
  intro x hx
  have n := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have d := ((leg r s).free.dd _ hx).continuousAt
  exact ((hu.d _ hx).continuousAt.mul (continuousAt_const.mul
    ((d.neg.mul (power_deriv _ x hx).continuousAt).div
      (continuous_ofReal.continuousAt.pow 2) (pow_ne_zero 2 n)))).continuousWithinAt

lemma impulse_bound (s : Sign) (u : Wave) {N : ℝ}
    (h : ∀ x : ℝ, x < 0 → ‖u x/(x:ℂ)‖ ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, x < 0 → ‖impulse P r s u x‖ ≤ B := by
  let k := -(I * conj P.BG / P.Λ) * (r:ℂ)^2 * extNorm r
  have n : 0 ≤ N := (norm_nonneg _).trans (h (-1) (by norm_num))
  refine ⟨‖k‖*N,by positivity,fun x hx => ?_⟩
  have f : impulse P r s u x = k * (u x/(x:ℂ)) * exp (-I*r*s.v*x)*power (ix P.l) x := by
    simp only [impulse,kick,k,leg,external,light,plane]
    have nx := ofReal_ne_zero.mpr hx.ne
    field_simp
  have j : ‖power (ix P.l) x‖ = 1 := by
    rw [power,Complex.norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
    simp [ix]
  have z : (-I*r*s.v*x).re = 0 := by
    rcases sq_eq_one_iff.mp s.sq with a|a <;> simp [a]
  rw [f,norm_mul,j,mul_one,norm_mul,norm_exp,z,Real.exp_zero,mul_one,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _)
end MWZ.Original.Bridge.Raw
