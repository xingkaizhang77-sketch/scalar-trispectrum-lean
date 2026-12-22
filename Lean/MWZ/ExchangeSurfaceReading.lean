module
public import MWZ.ExchangeDirectWick

/-! Conversion from an ordinary damped hard-axis integral to the
common SK reading, preserving the order of the two limits. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Spectrum Clock.Bulk.SK
variable {A : ℂ} {W : Wave}

lemma ordinary (hw : Bulk.Reg W)
    (j : ∀ e : ℝ, 0<e → IntegrableOn (fun t => InIn.damping e (-t) * W t) (Iio (0:ℝ)))
    (k : Tendsto (fun e => ∫ t in Iio (0:ℝ), InIn.damping e (-t) * W t) pos0 (𝓝 A)) :
    Reads (fun w => ∫ t in w.a..w.b, W t) A := by
  refine ⟨?_,_,fun e he => ExchangeDirect.from_window hw (j e he),k⟩
  intro e a _ ha hs
  have z : ContinuousOn (fun t => W (-t)) (Ioi (0:ℝ)) :=
    hw.comp continuous_neg.continuousOn fun _ ht => neg_lt_zero.mpr ht
  have c : ContinuousOn (sampleAt (fun w => ∫ t in w.a..w.b, W t) a) (uIcc a a⁻¹) := by
    have g := intervalIntegral.continuousOn_primitive_interval (μ:=volume)
      ((z.mono (fun _ ht => InIn.pos ha hs ht : uIcc a a⁻¹ ⊆ Ioi 0)).integrableOn_uIcc)
    apply g.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,InIn.pos ha hs ht⟩]
    exact (intervalIntegral.integral_comp_neg W).symm
  exact ((show Continuous (InIn.weightAt e) by unfold InIn.weightAt;fun_prop).continuousOn.mul c).intervalIntegrable

end MWZ.ExchangeSurface
