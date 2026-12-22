module
public import MWZ.InnerPaper
import all Clock.BDModeArcs
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! The integral of the absolute value on either connecting arc vanishes. This bound is uniform even if the tilt shrinks while the endpoints are removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

def major (l m x : ℝ) := ∫ y : ℝ in (-(Real.pi/2))..0, ‖radialLog l m (x+y*I)‖
private lemma norm_zero_arc (l m : ℝ) (hm : m ≠ 0) (f : Filter ℝ) [f.IsCountablyGenerated]
    (C : ℝ) (w : ℝ → ℝ → ℝ)
    (hb : ∀ᶠ (x : ℝ) in f, ∀ y ∈ arc, ‖radialLog l m (x+y*I)‖ ≤ w x y ∧ w x y ≤ C)
    (ht : ∀ y ∈ arc, Tendsto (fun x => w x y) f (𝓝 0)) :
    Tendsto (major l m) f (𝓝 0) := by
  have e : MeasurableSet arc := measurableSet_Ioc
  have j : -(Real.pi/2) ≤ 0 := by linarith [Real.pi_pos]
  unfold major
  simp only [intervalIntegral.integral_of_le j]
  have p := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict arc)
    (F := fun x y : ℝ => ‖radialLog l m (x+y*I)‖) (l := f) (f := fun _ => (0:ℝ))
    (fun _ => C) (.of_forall fun x => (angular l m x hm).norm.aestronglyMeasurable e)
    (hb.mono (fun x hx => (ae_restrict_mem e).mono fun y hy =>
      by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hx y hy).1.trans (hx y hy).2)) (integrableOn_const (by simp [arc]))
    ((ae_restrict_mem e).mono fun y hy =>
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hx =>
          (hx y hy).1) (ht y hy)))
  simpa [arc] using p

/-- The small-radius arc vanishes by the bounded late branches and the
large-radius arc by the uniform saddle estimate. The nondecaying endpoint
of the latter has measure zero. -/
theorem uniform_arc (l m : ℝ) (hm : m ≠ 0) :
    Tendsto (major l m) atBot (𝓝 0) ∧ Tendsto (major l m) atTop (𝓝 0) := by
  let N := Real.exp (Real.pi*|l|)
  have n : 0 < N := Real.exp_pos _
  have r (x y : ℝ) (hy : y ∈ arc) : Real.exp (-(Real.exp x*Real.cos y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos (Real.exp_pos x) (arc_cos hy)).le)
  constructor
  · obtain ⟨C,hc⟩ := small_bound m
    apply norm_zero_arc l m hm atBot (N*|C|) (fun x _ => N*(Real.sqrt (Real.exp x)*|C|))
    · filter_upwards [eventually_le_atBot 0] with x hx
      intro y hy
      have e := Real.exp_le_one_iff.mpr hx
      have b := hc _ (ray_pos x hy).le (ne_of_apply_ne re (ray_pos x hy).ne') (by rw [ray_norm];linarith)
      constructor
      · apply (angular_bound l m x y hy).trans
        exact mul_le_mul (mul_le_of_le_one_right n.le (r x y hy))
          (mul_le_mul_of_nonneg_left (b.trans (le_abs_self C)) (Real.sqrt_nonneg _))
          (by positivity) n.le
      · apply mul_le_mul_of_nonneg_left _ n.le
        exact mul_le_of_le_one_left (abs_nonneg C) (by simpa using Real.sqrt_le_sqrt e)
    intro y _
    simpa using (Real.tendsto_exp_atBot.sqrt.mul_const |C|).const_mul N
  · obtain ⟨C,hc⟩ := large_bound m hm
    apply norm_zero_arc l m hm atTop (N*|C|)
      (fun x y => N*Real.exp (-(Real.exp x*Real.cos y))*|C|)
    · filter_upwards [eventually_ge_atTop 0] with x hx
      intro y hy
      have b := hc _ (ray_pos x hy) (by rw [ray_norm];linarith [Real.one_le_exp_iff.mpr hx])
      rw [ray_norm,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
      constructor
      · exact (angular_bound l m x y hy).trans
          (mul_le_mul_of_nonneg_left (b.trans (le_abs_self C)) (by positivity))
      · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right n.le (r x y hy)) (abs_nonneg _)
    intro y hy
    have e := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.atTop_mul_const (arc_cos hy)))
    simpa [Function.comp_def] using (e.const_mul N).mul_const |C|

end MWZ.Incline
