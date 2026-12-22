module
public import MWZ.PastTail
/-! Summability in the second time. This estimate does not require
the later mode to have nonzero frequency. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Spectrum

structure Later (β : ℝ) (g : Wave) : Prop where
  cont : ContinuousOn g (Ioi 0)
  small : IntegrableOn g (Ioc 0 1)
  large : IntegrableOn (fun z : ℝ => z^(β-1) * ‖g z‖) (Ioi 1)

variable {β e : ℝ} {f g : Wave}

lemma Later.major (L : Later β g) :
    IntegrableOn (fun z : ℝ => (max z 1)^(β-1) * ‖g z‖) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · apply L.small.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    simp [max_eq_right (mem_Ioc.mp hz).2]
  · apply L.large.congr_fun _ measurableSet_Ioi
    intro z hz
    simp only [max_eq_left (mem_Ioi.mp hz).le]

namespace Early
variable (A : Early β f) (L : Later β g)

include A in
lemma earlier_meas (e : ℝ) : StronglyMeasurable (earlier f e) := by
  let s := {x : ℝ × ℝ | max x.1 1 < x.2}
  have h : MeasurableSet s := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : ContinuousOn (fun x : ℝ × ℝ => D e x.1 x.2 0 * f x.2) s := by
    apply ContinuousOn.mul (by unfold D part;fun_prop)
    exact fun x hx => ((A.deriv x.2 ((le_max_right _ _).trans (le_of_lt hx))).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  have m := (b.measurable_piecewise (g := fun _ => 0) continuousOn_const h).stronglyMeasurable
  convert m.integral_prod_right' (ν := volume) using 1
  funext z
  rw [earlier,← integral_indicator measurableSet_Ioi]
  congr 1

include A L in
theorem late_int (he : 0<e) :
    IntegrableOn (fun z => earlier f e z * g z) (Ioi 0) := by
  apply (L.major.const_mul A.amount).mono'
  · exact (A.earlier_meas e).aestronglyMeasurable.mul (L.cont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.uniform he (mem_Ioi.mp hz).le) (norm_nonneg _)

include A L in
theorem ordered_limit :
    Tendsto (fun e => ∫ z in Ioi (0:ℝ), earlier f e z * g z) pos0 (𝓝 0) := by
  suffices Tendsto (fun e => ∫ z in Ioi (0:ℝ), earlier f e z * g z) pos0 (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℂ))) by simpa
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (L.major.const_mul A.amount) ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (A.late_int L he).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A.uniform he (mem_Ioi.mp hz).le) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  simpa using (A.vanishes (mem_Ioi.mp hz).le).mul_const (g z)
end Early
end MWZ.Past
