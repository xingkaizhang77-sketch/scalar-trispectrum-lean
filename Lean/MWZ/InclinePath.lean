module
public import MWZ.InclineRay
import all Clock.BDModeArcs
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! Unreduced light leg on the contour. The derivative leg already carries the two powers of z. The late arc is part of the contour. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

def weight (y : Bool) (w : ℂ) := if y then (1:ℂ) else (1+exp w)/(exp w)^2
def raw (l m : ℝ) (y : Bool) (w : ℂ) := weight y w * radialLog l m w
def edge : ℝ := -(Real.pi/2)
def arcPart (l m : ℝ) (y : Bool) (x θ : ℝ) :=
  I * ∫ t : ℝ in edge..θ, raw l m y (x+t*I)
def path (l m : ℝ) (y : Bool) (θ a b : ℝ) :=
  (∫ x : ℝ in a..b, raw l m y (x+θ*I)) + arcPart l m y a θ

variable (l m : ℝ) (hm : m ≠ 0) (y : Bool) {θ : ℝ}

lemma weight_diff : Differentiable ℂ (weight y) := by
  unfold weight
  cases y <;> simp only [ite_true,Bool.false_eq_true,ite_false]
  · exact (differentiable_const 1 |>.add differentiable_id.cexp).div
      (differentiable_id.cexp.pow 2) (fun w => pow_ne_zero _ (exp_ne_zero w))
  · exact differentiable_const _

include hm in
lemma straighten (hθ : θ ∈ angles) (a b : ℝ) :
    path l m y θ a b = (∫ x : ℝ in a..b, raw l m y (x+edge*I)) + arcPart l m y b θ := by
  have e := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (raw l m y) ⟨a,edge⟩ ⟨b,θ⟩
    (((weight_diff y).continuous.continuousOn.mul (SoftRetarded.strip_cont l m)).mono (by
      intro w hw
      have r : w.im ∈ uIcc edge θ := hw.2
      rw [uIcc_of_le (show edge ≤ θ from hθ.1)] at r
      exact ⟨r.1,r.2.trans hθ.2⟩))
    (((weight_diff y).differentiableOn.mul (SoftRetarded.strip_diff l m hm)).mono (by
      intro w hw
      have h : edge ≤ θ := hθ.1
      have r : w.im ∈ Ioo edge θ := by simpa only [min_eq_left h,max_eq_right h,mem_preimage] using hw.2
      exact ⟨r.1,r.2.trans_le hθ.2⟩))
  simp only [smul_eq_mul] at e
  unfold path arcPart
  linear_combination -e

lemma light_bound {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : ‖weight y (x+t*I)‖ ≤ 2 := by
  have h : 1 ≤ ‖exp ((x:ℂ)+t*I)‖ := by simpa [norm_exp] using Real.one_le_exp_iff.mpr hx
  cases y
  · simp only [weight,Bool.false_eq_true,ite_false,norm_div,norm_pow]
    rw [div_le_iff₀ (by positivity : 0 < ‖exp ((x:ℂ)+t*I)‖ ^ 2)]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    nlinarith
  · norm_num [weight]

lemma arc_estimate {x : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ angles) :
    ‖arcPart l m y x θ‖ ≤ 2 * major l m x := by
  have h : edge ≤ θ := hθ.1
  have j : edge ≤ 0 := h.trans hθ.2
  have c : ContinuousOn (fun t : ℝ => radialLog l m (x+t*I)) (Icc edge 0) := by
    apply (SoftRetarded.strip_cont l m).comp (by fun_prop : ContinuousOn (fun t : ℝ => (x:ℂ)+t*I) (Icc edge 0))
    intro t ht
    change ((x:ℂ)+t*I).im ∈ Icc _ _
    simpa using (show t ∈ Icc (-(Real.pi/2)) 0 from ht)
  have d := ((weight_diff y).continuous.comp (by fun_prop : Continuous (fun t : ℝ => (x:ℂ)+t*I))).continuousOn.mul c
  rw [arcPart,norm_mul,norm_I,one_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm h).trans
  apply (intervalIntegral.integral_mono_interval (le_refl edge) h hθ.2
    (Eventually.of_forall fun _ => norm_nonneg _) (d.norm.intervalIntegrable_of_Icc j)).trans
  unfold major
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono j (d.norm.intervalIntegrable_of_Icc j)
    ((c.norm.intervalIntegrable_of_Icc j).const_mul 2)
  intro t
  change ‖weight y ((x:ℂ)+t*I) * radialLog l m ((x:ℂ)+t*I)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (light_bound y hx t) (norm_nonneg _)

include hm in
theorem past_arc {ι : Type} {f : Filter ι} {b Θ : ι → ℝ} (hb : Tendsto b f atTop)
    (hΘ : ∀ᶠ i in f, Θ i ∈ angles) :
    Tendsto (fun i => arcPart l m y (b i) (Θ i)) f (𝓝 0) := by
  have H := (((uniform_arc l m hm).2.comp hb).const_mul 2)
  rw [mul_zero] at H
  exact squeeze_zero_norm' ((hb.eventually (eventually_ge_atTop 0) |>.and hΘ).mono
    fun _ h => arc_estimate l m y h.1 h.2) H
end MWZ.Incline
