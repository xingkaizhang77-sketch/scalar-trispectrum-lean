module
public import MWZ.EvenSum
/-! Control of the initial tail without a uniform bound at the other endpoint. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late
variable {F : Times n → ℂ}
def earlyZone (y : Times n) := ∃ j, y j ≤ -1
def gap (F : Times n → ℂ) (a : ℝ) (x : ℝ × ℝ) (t : Times n) :=
  ((box (R a x) n).indicator F t - (region x.2 n).indicator F t) / (x.1:ℂ)^(3/2:ℂ)

lemma away {x : ℝ × ℝ} (ha : a<0) (hx : 0<x.1 ∧ x.2<0) (h : a/x.1 ≤ -1)
    (y : Times n) (hy : y ∈ region x.2 n) (m : y ∉ box (R a x) n) :
    earlyZone y := by
  by_contra d
  apply m
  rw [crop_eq ha hx]
  intro j v
  exact ⟨le_trans h (le_of_not_ge (fun z => d ⟨j,z⟩)),hy j v⟩

lemma region_sub {x : ℝ × ℝ} (ha : a<0) (hx : 0<x.1 ∧ x.2<0)
    {y : Times n} (hy : y ∈ box (R a x) n) : y ∈ region x.2 n := by
  rw [crop_eq ha hx] at hy
  exact fun j v => (hy j v).2

lemma gap_zero {x : ℝ × ℝ} (ha : a<0) (hx : 0<x.1 ∧ x.2<0)
    {y : Times n} (hy : y ∈ box (R a x) n) : gap F a x y = 0 := by
  rw [gap,indicator_of_mem hy,indicator_of_mem (region_sub ha hx hy),sub_self,zero_div]

lemma gap_limit (ha : a<0)
    (g : ∀ b : ℝ, b<0 → Integrable F (Window.base (past b) n))
    {C : ℝ} (c : 0≤C)
    (v : ∀ t, Tilt.neg t → earlyZone t → ‖F t‖ * rad t ^ 2 ≤ C * ‖Tilt.env t‖) :
    Tendsto (fun x : ℝ × ℝ => ((∫ y, F y ∂Window.base (window (R a x)) n) -
      ∫ y, F y ∂Window.base (past x.2) n) / (x.1:ℂ)^(3/2:ℂ)) joint (𝓝 0) := by
  let ν := Window.base Tilt.allTime n
  have s (b : ℝ) : MeasurableSet (region b n) := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have z (x : ℝ × ℝ) (hx : 0<x.1 ∧ x.2<0) :
      Integrable ((box (R a x) n).indicator F) ν ∧ Integrable ((region x.2 n).indicator F) ν := by
    have a' : IntegrableOn F (region x.2 n) ν := by
      rw [IntegrableOn,show ν = _ from rfl,Tilt.open_at _ hx.2]
      exact g _ hx.2
    exact ⟨(a'.mono_set (fun _ h => region_sub ha hx h)).integrable_indicator (box_ms _),
      a'.integrable_indicator (s _)⟩
  have t : Tendsto (fun x => ∫ y, gap F a x y ∂ν) joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (Tilt.env_int.norm.const_mul (C/(-a)^2)) ?_
    · filter_upwards [start] with x hx
      exact (((z x hx).1.sub (z x hx).2).div_const _).aestronglyMeasurable
    · filter_upwards [start,Wedge.ht.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)),
        ((early ha).comp Wedge.ht).eventually (eventually_le_atBot (-1))] with x hx hx' d
      filter_upwards [Tilt.support n] with y hy
      by_cases j : y ∈ box (R a x) n
      · rw [gap_zero ha hx j,norm_zero]
        positivity
      by_cases m : y ∈ region x.2 n
      · have l := v y hy (away ha hx d y m j)
        have k := zone (W a x.2) hx.1 hx'.2.le y
          (show y ∈ region (W a x.2).b n by rw [window_eq ha hx.2];exact m) j
        rw [window_eq ha hx.2] at k
        rw [gap,indicator_of_notMem j,indicator_of_mem m,zero_sub,div_eq_mul_inv,norm_mul,norm_neg]
        change _ ≤ C/(-a)^2 * ‖Tilt.env y‖
        exact (mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans
          (by rw [← mul_div_assoc,div_mul_eq_mul_div];exact div_le_div_of_nonneg_right l (by positivity))
      · rw [gap,indicator_of_notMem j,indicator_of_notMem m,sub_self,zero_div,norm_zero]
        positivity
    · filter_upwards [Tilt.support n] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [start,(((early ha).comp Wedge.ht).prodMk bt).eventually
        (Tilt.eventually_in y hy)] with x hx h
      exact (gap_zero ha hx (show y ∈ box (R a x) n by rw [crop_eq ha hx]; exact h)).symm
  simp only [integral_zero] at t
  apply t.congr'
  filter_upwards [start] with x hx
  unfold gap
  rw [integral_div,integral_sub (z x hx).1 (z x hx).2,integral_indicator (box_ms _),
    integral_indicator (s _)]
  simp only [ν,Tilt.cut_eq,Tilt.open_at _ hx.2]

end MWZ.Even
