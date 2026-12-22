module
public import MWZ.CentralPrescription
/-! A common square r < x,y ≤ 1/r in the two dimensionless times.
Use the exact Jacobian x = h v y on the ordered subdomain. -/
open Complex Set Filter MeasureTheory Clock Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window

def squareCut (h r : ℝ) := {z : ℝ × ℝ | h*z.1*z.2 ∈ Ioc r r⁻¹ ∧ z.2 ∈ Ioc r r⁻¹}
lemma cut_meas (h r : ℝ) : MeasurableSet (squareCut h r) :=
  (measurableSet_Ioc.preimage ((measurable_const.mul measurable_fst).mul measurable_snd)).inter
    (measurableSet_Ioc.preimage measurable_snd)

lemma support :
    ∀ᵐ z ∂Ordered.planeMeasure, z ∈ Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
  rw [Ordered.planeMeasure,Ordered.interval,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

lemma exhaustive {h : ℝ} (hh : 0 < h) {F : ℝ × ℝ → ℂ}
    (hf : Integrable F Ordered.planeMeasure) :
    Tendsto (fun r => ∫ z, (squareCut h r).indicator F z ∂Ordered.planeMeasure)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂Ordered.planeMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    (.of_forall fun r => (hf.indicator (cut_meas h r)).aestronglyMeasurable)
    (.of_forall fun r => .of_forall fun z => ?_) hf.norm ?_
  · by_cases h1 : z ∈ squareCut h r <;> simp [h1]
  filter_upwards [support] with z hz
  have f {x : ℝ} (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0:ℝ), x ∈ Ioc r r⁻¹ :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)).and
      (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop x))
  apply tendsto_const_nhds.congr'
  filter_upwards [f (mul_pos (mul_pos hh hz.1.1) hz.2),f hz.2] with r a b
  exact (indicator_of_mem (show z ∈ squareCut h r from ⟨a,b⟩) F).symm

variable (p : Model) (n : ℕ) (u : Bool) {h e : ℝ}
def pulled (h e : ℝ) (z : ℝ × ℝ) :=
  (↑(h*z.2):ℂ) * finiteKernel p n u h e (h*z.1*z.2) z.2

lemma integrand (hh : 0 < h) (e : ℝ) :
    pulled p n u h e =ᵐ[Ordered.planeMeasure] fun z =>
      ((right p u:ℂ) - left p u) *
       (Ordered.rest (endAt p u) n (tilt (-I) e) h z -
        Ordered.rest (endAt p u) n (tilt I e) h z) := by
  filter_upwards [support] with z hz
  have c := Ordered.commutator_eq (endAt p u) (left p u) (right p u) e
    hh hz.1.1 hz.1.2 hz.2
  have pos := mul_pos hh (mem_Ioi.mp hz.2)
  simp only [pulled,exact_subtraction,Ordered.subtracted,Ordered.rest,
    show h*z.1*z.2/(h*z.2)=z.1 by rw [mul_right_comm,mul_div_cancel_left₀ _ pos.ne']]
  have nn := ofReal_ne_zero.mpr pos.ne'
  linear_combination (norm := (field_simp;ring_nf)) c

def truncated (h : ℝ) : InIn.Reg := fun e r =>
  ∫ z, (squareCut h r).indicator (pulled p n u h e) z ∂Ordered.planeMeasure

theorem remove (hh : 0 < h) (he : 0 < e) :
    Tendsto (truncated p n u h e) (𝓝[>] 0) (𝓝 (integrated p n u h e)) := by
  obtain ⟨f,a⟩ := Ordered.rest_integral (endAt p u) n
    (show 0 < (tilt (-I) e).re by simpa [tilt]) hh.le
  obtain ⟨g,b⟩ := Ordered.rest_integral (endAt p u) n
    (show 0 < (tilt I e).re by simpa [tilt]) hh.le
  have t := integrand p n u hh e
  have j : Integrable (pulled p n u h e) Ordered.planeMeasure :=
    ((f.sub g).const_mul _).congr t.symm
  have k := exhaustive hh j
  rw [integral_congr_ae t,integral_const_mul,integral_sub f g,a,b] at k
  rw [calculated p n u hh he]
  exact k

theorem evaluate (hh : 0 < h) :
    Evaluates (truncated p n u h) (regularValue p n u h) :=
  ⟨integrated p n u h, fun _ he => remove p n u hh he,(exact_ratio p n u hh).1⟩
end MWZ.Central
