module
public import MWZ.EndAverage
/-! A reciprocal-scale average keeps the prescribed limit. Integrability
is needed only on a tail. The starting scale is arbitrary on that tail. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Spectrum
variable {f : ℝ → ℂ} {z : ℂ} {A : ℝ}

lemma tail_int (h : Measurable f) (t : Tendsto f atTop (𝓝 z)) :
    ∀ᶠ A in atTop, 0<A ∧ ∀ B C : ℝ, A ≤ B → B ≤ C → IntervalIntegrable f volume B C := by
  obtain ⟨M,u⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t 1 one_pos)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop M] with a ha j
  refine ⟨ha, fun b c l r => IntegrableOn.intervalIntegrable ?_⟩
  rw [uIcc_of_le r]
  apply (integrableOn_const (C := 1+‖z‖) (s := Icc b c) measure_Icc_lt_top.ne).mono' h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have y := u x (j.trans (l.trans hx.1))
  rw [dist_eq] at y
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left y.le _)

def mean (A : ℝ) (f : ℝ → ℂ) (t : ℝ) := (∫ r in A..t, f r) / (t:ℂ)

theorem mean_limit (v : Tendsto f atTop (𝓝 z)) (a : 0<A)
    (j : ∀ B C : ℝ, A ≤ B → B ≤ C → IntervalIntegrable f volume B C) :
    Tendsto (mean A f) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨M,h⟩ := eventually_atTop.mp ((eventually_ge_atTop A).and
    (Metric.tendsto_nhds.mp v (e/2) (by positivity)))
  let c := (∫ x in A..M, f x) - (M:ℂ)*z
  have l := (h M le_rfl).1
  have m := a.trans_le l
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (2*‖c‖/e)] with t ht i
  have b := m.trans_le ht
  have n : ‖∫ r in M..t, (f r - z)‖ ≤ e/2 * |t-M| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le ht] at hx
    simpa [dist_eq] using (h x hx.1.le).2.le
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at n
  have r : mean A f t - z = (c + ∫ x in M..t, (f x - z)) / t := by
    rw [mean,← intervalIntegral.integral_add_adjacent_intervals (j A M le_rfl l) (j M t l ht),
      intervalIntegral.integral_sub (j M t l ht) intervalIntegrable_const,intervalIntegral.integral_const,
      real_smul,ofReal_sub]
    unfold c
    have w := ofReal_ne_zero.mpr b.ne'
    field_simp
    ring
  rw [dist_eq,r,norm_div,norm_real,Real.norm_of_nonneg b.le,div_lt_iff₀ b]
  apply (norm_add_le _ _).trans_lt
  have d := (div_lt_iff₀ he).mp i
  nlinarith [mul_pos he m]
end MWZ.Branch
