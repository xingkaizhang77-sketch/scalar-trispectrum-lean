module
public import MWZ.OpenAct
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Exact separation of a finite one-vertex interval. The cutoff term is signed and is not discarded. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable (W : Cutoffs) (F : Times 1 → ℂ)

lemma pi_one (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ t, F t ∂Window.base μ 1) = ∫ t, F ![t] ∂μ := by
  have h (t : Times 1) : ![t 0] = t := by ext i; fin_cases i; rfl
  have j := (measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ)
    (fun _ => μ)).integral_comp' (fun t => F ![t])
  change (∫ t : Times 1, F ![t 0] ∂Window.base μ 1) = _ at j
  simpa only [h] using j

lemma divide (hw : W.a ≤ W.b) (h : Integrable F (Window.base (Span.past W.b) 1)) :
    (∫ t, F t ∂Window.base (Span.past W.b) 1) =
    (∫ t, F t ∂Window.base (Span.past W.a) 1) +
    ∫ t, F t ∂Window.base (window W) 1 := by
  have := Span.total W.hb
  have := Span.total W.ha
  have z : (Window.base (Span.past W.b) 1).restrict (box W 1)ᶜ =
      Window.base (Span.past W.a) 1 := by
    have r : (box W 1)ᶜ =ᵐ[Window.base (Span.past W.b) 1]
        univ.pi (fun _ : Fin 1 => Iio W.a) := by
      filter_upwards [Span.supp W.b W.hb] with t ht
      have h0 : t 0 ≤ W.b := ht 0 (mem_univ _)
      simp [box,Set.mem_pi]
      change t 0 ∉ Icc W.a W.b ↔ _
      simp [h0]
    rw [Measure.restrict_congr_set r, Window.base, Measure.restrict_pi_pi]
    have e : (Span.past W.b).restrict (Iio W.a) = Span.past W.a := by
      rw [Span.past,restrict_withDensity measurableSet_Iio,
        Measure.restrict_restrict_of_subset (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hw)),
        Measure.restrict_congr_set Iio_ae_eq_Iic]
      rfl
    exact congrArg (fun μ => Window.base μ 1) e
  rw [← integral_add_compl (Span.box_ms W) h,z,Span.cut,add_comm]

lemma lift1 (x : ℝ) : ‖(![x] : Times 1)‖ = |x| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    fin_cases i
    simp
  simpa using norm_le_pi_norm (![x] : Times 1) 0

lemma missing_bound {e t : ℝ} (he : 0<e) (ha : 0<t) : ‖damping e t-1‖ ≤ e^2 * t^2 := by
  have i := (show Continuous (InIn.weightAt e) by unfold InIn.weightAt;fun_prop).intervalIntegrable 0 t (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := damping e) (f' := fun x => -InIn.weightAt e x)
    (fun x _ => damping_deriv e x) i.neg
  rw [show damping e 0 = 1 by simp [damping]] at h
  rw [← h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e^2*t) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le ha.le] at hx
    have ht0 := hx.1
    rw [norm_neg,InIn.weightAt,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
      sq_abs,norm_real,Real.norm_eq_abs,abs_of_pos ht0,norm_exp,neg_mul,
      neg_re,← ofReal_mul,ofReal_re]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _))
  rw [sub_zero,abs_of_pos ha]; ring
end MWZ.OpenEnd
