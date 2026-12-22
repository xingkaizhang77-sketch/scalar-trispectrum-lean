module
public import MWZ.ShoreHalf
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The early wing contributes no local oscillatory coefficient, including when the common late cutoff goes first. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

def lateSet := Ioo (-1:ℝ) 0
def takeTime (F : ℝ × ℝ → Wave) (x : ℝ × ℝ) :=
  (Ioc (-1:ℝ) x.2).indicator (F x)
lemma clip (F : ℝ × ℝ → Wave) {x : ℝ × ℝ} (hx : x.2 ∈ Ioo (-1:ℝ) 0) :
    (∫ t in lateSet, takeTime F x t) = ∫ t in (-1:ℝ)..x.2, F x t := by
  rw [intervalIntegral.integral_of_le hx.1.le,takeTime,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (-1:ℝ) x.2 ⊆ lateSet from fun _ h => ⟨h.1,h.2.trans_lt hx.2⟩)]
lemma eventual : ∀ᶠ x in Wedge.joint, x.1 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ lateSet :=
  (Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos)).and
    (Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)))

variable (F : ℝ × ℝ → Wave)
lemma dominated {M : ℝ} (hm : 0≤M)
    (me : ∀ x : ℝ × ℝ, x.2<0 → AEStronglyMeasurable (F x) (volume.restrict (Ioc (-1:ℝ) x.2)))
    (g : ∀ x : ℝ × ℝ, 0<x.1 → x.1≤1 → ∀ u ∈ Ico (-1:ℝ) 0, ‖F x u‖ ≤ M*x.1^2*half u)
    (l : ∀ h : ℝ, 0<h → h≤1 → ∀ u ∈ lateSet, Inner.has (fun b => F (h,b) u)) :
    Good (fun x => ∫ t in (-1:ℝ)..x.2,F x t) ∧
      ∀ᶠ x in Wedge.joint, IntervalIntegrable (F x) volume (-1) x.2 := by
  let ν := volume.restrict lateSet
  have m : ∀ᶠ x in Wedge.joint, AEStronglyMeasurable (takeTime F x) ν := by
    filter_upwards [Wedge.start] with x hx
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (me x hx.2)).mono_measure
      Measure.restrict_le_self
  have a : ∀ᶠ x in Wedge.joint, ∀ᵐ t ∂ν, ‖takeTime F x t‖ ≤ M*half t := by
    filter_upwards [eventual] with x hx
    filter_upwards [ae_restrict_mem (show MeasurableSet lateSet from measurableSet_Ioo)] with u hu
    refine (norm_indicator_le_norm_self _ _).trans ((g x hx.1.1 hx.1.2.le _ ⟨hu.1.le,hu.2⟩).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm
      (pow_le_one₀ hx.1.1.le hx.1.2.le)) (half_pos' u hu.2)
  have i : Integrable (fun u => M*half u) ν := half_int.const_mul M
  refine ⟨⟨?_,?_⟩,?_⟩
  · have z : Tendsto (fun x => ∫ u, takeTime F x u ∂ν) Wedge.joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ m a i ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet lateSet from measurableSet_Ioo)] with u hu
      have k := (((Wedge.ht.mono_right nhdsWithin_le_nhds).pow 2).const_mul M).mul_const (half u)
      simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at k
      apply squeeze_zero_norm' _ k
      filter_upwards [eventual] with x hx
      exact (norm_indicator_le_norm_self _ _).trans (g x hx.1.1 hx.1.2.le _ ⟨hu.1.le,hu.2⟩)
    rw [integral_zero] at z
    exact z.congr' (eventual.mono fun _ hx => clip F hx.2)
  · unfold Inner.finishes
    filter_upwards [m.curry,a.curry,Ioo_mem_nhdsGT one_pos] with h mh ah hh
    let L := fun u => limUnder future (fun b => F (h,b) u)
    have z : Tendsto (fun b => ∫ u, takeTime F (h,b) u ∂ν) future (𝓝 (∫ u,L u ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ mh ah i ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet lateSet from measurableSet_Ioo)] with u hu
      apply (l h hh.1 hh.2.le u hu).out.congr'
      filter_upwards [Ioo_mem_nhdsLT hu.2] with b hb
      exact (indicator_of_mem (show u ∈ Ioc (-1:ℝ) b from ⟨hu.1,hb.1.le⟩) (F (h,b))).symm
    refine ⟨_,z.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b hb using clip F (x:=(h,b)) hb
  filter_upwards [eventual,a,m] with x hx ax mx
  have k := i.mono' mx ax
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.1.le]
  have t : Ioc (-1:ℝ) x.2 ⊆ lateSet := fun _ h => ⟨h.1,h.2.trans_lt hx.2.2⟩
  unfold takeTime ν at k
  rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,Measure.restrict_restrict_of_subset t] at k
  exact k

variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

include hl eq ss st hd hd' in
theorem integrated :
    Good (fun x => ∫ u in (-1:ℝ)..x.2, extra p q hl eq s t δ x u) ∧
    ∀ᶠ x in Wedge.joint, IntervalIntegrable (extra p q hl eq s t δ x) volume (-1) x.2 := by
  obtain ⟨M,m,g⟩ := extra_bound p q ss st hd hd' hl eq
  apply dominated _ m (fun _ => extra_int p q hl eq s t δ) g
  intro h hh h1 u hu
  have a : -1 ≤ h*u := by nlinarith [mul_le_mul_of_nonneg_left hu.1.le hh.le]
  obtain ⟨z,r⟩ := wing_fixed p hl eq q a
  have m : Inner.has (fun b => wingSum p hl eq q (h*b) (h*u)) := ⟨z,r.comp (Wedge.one hh)⟩
  exact (((m.divide (Strip.diameter h)).scale (Mean.cycle p q h)).scale
    (Strip.late p q ![true] s t δ u)).scale (Strip.weightTime u)
end MWZ.Shore
