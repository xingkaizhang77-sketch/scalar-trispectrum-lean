module
public import MWZ.InnerRows
/-! Future convergence on an interval with fixed lower boundary and either fixed or moving upper boundary. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

lemma panel {F : ℝ → Wave} {a c : ℝ} (_ha : a<c)
    (v : ℝ → ℝ) (H : ∀ᶠ d in future, a ≤ v d ∧ v d ≤ c)
    (A : ∀ t ∈ Ioo a c, ∀ᶠ d in future, t ≤ v d)
    (C : ℝ) (hC : 0≤C)
    (reg : ∀ᶠ d in future, ContinuousOn (F d) (Icc a (v d)))
    (bound : ∀ᶠ d in future, ∀ t ∈ Icc a (v d), ‖F d t‖ ≤ C)
    (lim : ∀ t ∈ Ioo a c, has (fun d => F d t)) :
    has (fun d => ∫ t in a..v d, F d t) := by
  let ν := volume.restrict (Ioc a c)
  let K (d : ℝ) := (Ioc a (v d)).indicator (F d)
  let J t := limUnder future (fun d => F d t)
  have : IsFiniteMeasure ν := by
    unfold ν
    exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have T : Tendsto (fun d => ∫ t, K d t ∂ν) future (𝓝 (∫ t, J t ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const C) ?_
    · filter_upwards [reg] with d hd
      exact ((hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [bound] with d h
      filter_upwards with t
      by_cases e : t ∈ Ioc a (v d)
      · rw [show K d t = _ from indicator_of_mem e (F d)]
        exact h t (Ioc_subset_Icc_self e)
      · rw [show K d t = 0 from indicator_of_notMem e (F d),norm_zero]
        exact hC
    · have mem : ∀ᵐ t ∂ν, t ∈ Ioo a c := by
        rw [show ν = volume.restrict (Ioo a c) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [mem] with t ht
      apply (lim t ht).out.congr'
      filter_upwards [A t ht] with d hd
      exact (indicator_of_mem (show t ∈ Ioc a (v d) from ⟨ht.1,hd⟩) (F d)).symm
  refine ⟨_,T.congr' ?_⟩
  filter_upwards [H] with d hd
  unfold K ν
  rw [intervalIntegral.integral_of_le hd.1,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hd.2)]

open MWZ.Strip MWZ.Wedge

variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a e : ℝ} (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)

lemma kernel (hh : 0<h) {t : ℝ} (ht : t<0) :
    has (fun d => Strip.kernel p hi hj q ha (h,d) t) := by
  apply (((Inner.value p hi hj q true ha hh ht).sub
    (Inner.value p hi hj q false ha hh ht)).scale (Mean.cycle p q h)).same
  filter_upwards [self_mem_nhdsWithin] with d hd
  have z : (h*t,h*d).1<0 ∧ (h*t,h*d).2<0 := ⟨mul_neg_of_pos_of_neg hh ht,mul_neg_of_pos_of_neg hh hd⟩
  simp only [Even.val,Mean.normalized,Strip.kernel,← sub_div,Wedge.window_eq ha (show d<0 from hd)]
  rw [← Even.strip_eq _ _ _ _ _ z]
  rfl
lemma integr (k l : Vec) (e : ℝ) (hh : 0<h) {t : ℝ} (ht : t<0) :
    has (fun d => Strip.integr p hi hj q ha s k l e (h,d) t) :=
  ((Inner.kernel p hi hj q ha hh ht).scale (Strip.late p q s k l e t)).scale (weightTime t)
lemma oscillator (v : ℝ) : has (osc v) := by
  have hz : Tendsto (fun t : ℝ => t) future (𝓝 0) := nhdsWithin_le_nhds
  have g := ((hz.neg.pow 3).sqrt)
  simp only [neg_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Real.sqrt_zero] at g
  refine ⟨0,squeeze_zero_norm' ?_ g⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mag_osc v ht).le
lemma primitive (i j k l : Vec) (e t : ℝ) :
    has (fun d => Strip.primitive p q s i j k l e d t) := by
  have f (u : Bool) := (((oscillator (index p.m u + Split.freq p q)).sub
    (constant (osc (index p.m u + Split.freq p q) t))).scale
    (Strip.total p q i j / Δ (index p.m u + Split.freq p q))).scale (Order.basis p u t)
  simp only [Strip.primitive,model,Fintype.sum_bool,Strip.mono]
  exact (((f true).add (f false)).scale (Strip.late p q s k l e t)).scale (weightTime t)
end MWZ.Inner
