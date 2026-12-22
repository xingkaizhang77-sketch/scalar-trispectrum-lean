module
public import MWZ.ExchangeFP

/-! Remove the common logarithm at fixed, nonzero soft momentum on the
actual branch sum. The finite value of the reference is kept until the
soft coefficient has been measured. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
variable {p : Model} {P : Bool → Wave} {q v : ℝ} {W Z : Wave} {L A : ℂ}

def subtract (p : Model) (W : Wave) (L : ℂ) (q : ℝ) (w : ℝ × ℝ) :=
  (∫ t in w.1..w.2, W t) + L * (ExchangeReference.factor p q *
    ExchangeReference.residue p * Real.log (-w.2))

lemma release_on (i : IntegrableOn W (Iio 0)) :
    Tendsto (fun w : ℝ × ℝ => ∫ t in w.1..w.2, W t) Tilt.ends
      (𝓝 (∫ t in Iio (0:ℝ), W t)) := by
  let J := fun w : ℝ × ℝ => Ioc w.1 w.2
  have j : Tendsto (fun w => ∫ t in Iio (0:ℝ), (J w).indicator W t) Tilt.ends
      (𝓝 (∫ t in Iio (0:ℝ), W t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖W t‖)
      (.of_forall fun w => i.aestronglyMeasurable.indicator measurableSet_Ioc)
      (.of_forall fun w => .of_forall fun t => norm_indicator_le_norm_self _ _) i.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((show Tendsto Prod.fst Tilt.ends atBot from tendsto_fst).eventually
      (eventually_lt_atBot t)), ((show Tendsto Prod.snd Tilt.ends future from tendsto_snd).eventually
      (Ioo_mem_nhdsLT (mem_Iio.mp ht)))] with w a b
    exact (indicator_of_mem (show t ∈ J w from ⟨a,b.1.le⟩) W).symm
  apply j.congr'
  filter_upwards [Tilt.allowed_ends,
    ((show Tendsto Prod.fst Tilt.ends atBot from tendsto_fst).eventually (eventually_lt_atBot (-1:ℝ))),
    ((show Tendsto Prod.snd Tilt.ends future from tendsto_snd).eventually
      (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)))] with w z a b
  have s : J w ⊆ Iio 0 := fun _ ht => ht.2.trans_lt z.2
  rw [integral_indicator (show MeasurableSet (J w) from measurableSet_Ioc),
    Measure.restrict_restrict (show MeasurableSet (J w) from measurableSet_Ioc),
    inter_eq_self_of_subset_left s,intervalIntegral.integral_of_le (a.trans b.1).le]

lemma release (hp : Physical p P) (ha : p.α ≠ 0) (hq : 0<q)
    (i : IntegrableOn (fun t => W t + L * ExchangeReference.ref p q t) (Iio 0)) :
    Tendsto (subtract p W L q) Tilt.ends (𝓝 ((∫ t in Iio (0:ℝ), W t +
      L * ExchangeReference.ref p q t) - L * ExchangeReference.readout p q)) := by
  have j := ExchangeReference.contact_limit hp ha hq
  rw [ExchangeReference.readout,j.limUnder_eq]
  have a : Bulk.Reg (ExchangeReference.ref p q) := by
    apply ((continuousOn_const (c := ExchangeReference.factor p q * (q:ℂ))).mul
      ((ExchangeReference.reg hp ha).comp (show ContinuousOn (fun t => q*t) (Iio 0) by fun_prop)
        (fun _ ht => mul_neg_of_pos_of_neg hq ht))).congr
    intro t ht
    exact ExchangeReference.weight hp ht hq
  apply ((release_on i).sub (j.const_mul L)).congr'
  filter_upwards [Tilt.allowed_ends] with w z
  have t : IntervalIntegrable (fun x => L * ExchangeReference.ref p q x) volume w.1 w.2 :=
    ((a.mono (InIn.negInterval z.1 z.2)).intervalIntegrable).const_mul _
  have b : IntervalIntegrable (fun t => W t + L * ExchangeReference.ref p q t) volume w.1 w.2 :=
    intervalIntegrable_iff.mpr (i.mono_set (uIoc_subset_uIcc.trans (InIn.negInterval z.1 z.2)))
  have d : IntervalIntegrable W volume w.1 w.2 := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using b.sub t
  rw [subtract,ExchangeReference.finite,intervalIntegral.integral_add d t,
    intervalIntegral.integral_const_mul]
  ring

lemma sample_zero (hv : v ≠ 0) (hw : Tendsto W pos0 (𝓝 0)) :
    Tendsto (Triad.sample v W) pos0 (𝓝 0) := by
  apply identify (B := 0) hv
  simpa using hw

lemma restore (hp : Physical p P) (ha : p.α ≠ 0) (hv : v ≠ 0) (hl : Tendsto Z pos0 (𝓝 L))
    (hw : Tendsto (Triad.sample v W) pos0 (𝓝 A)) :
    Tendsto (Triad.sample v (fun q => W q - Z q * ExchangeReference.readout p q)) pos0 (𝓝 A) := by
  have j : Tendsto (ExchangeReference.readout p) pos0 (𝓝 0) := by
    apply (ExchangeReference.absent p (ExchangeReference.constant p) (ExchangeReference.residue p)).congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (ExchangeReference.contact_limit hp ha hk).limUnder_eq.symm
  have b := hl.mul j
  rw [mul_zero] at b
  have c := hw.sub (sample_zero hv b)
  rw [sub_zero] at c
  exact c.congr fun _ => by simp only [Triad.sample]; ring
end MWZ.ExchangeDirect
