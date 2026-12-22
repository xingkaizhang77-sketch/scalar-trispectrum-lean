module
public import MWZ.InnerSix
/-! Convergence of the finite initial-time difference at fixed hard ratio. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}

open MWZ.Window.Late
variable {F : Times n → ℂ}
lemma early_gap (ha : a<0)
    (g : ∀ b : ℝ, b<0 → Integrable F (Window.base (Span.past b) n))
    {C : ℝ} (c : 0≤C)
    (v : ∀ t, Tilt.neg t → earlyZone t → ‖F t‖ * rad t ^ 2 ≤ C * ‖Tilt.env t‖) :
    finishes (fun x : ℝ × ℝ => ((∫ y, F y ∂Window.base (window (R a x)) n) -
      ∫ y, F y ∂Window.base (Span.past x.2) n) / (x.1:ℂ)^(3/2:ℂ)) := by
  let ν := Window.base Tilt.allTime n
  have s (b : ℝ) : MeasurableSet (region b n) := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have z (x : ℝ × ℝ) (hx : 0<x.1 ∧ x.2<0) :
      Integrable ((box (R a x) n).indicator F) ν ∧ Integrable ((region x.2 n).indicator F) ν := by
    have a' : IntegrableOn F (region x.2 n) ν := by
      rw [IntegrableOn,show ν = _ from rfl,Tilt.open_at _ hx.2]
      exact g _ hx.2
    exact ⟨(a'.mono_set (fun _ h => region_sub ha hx h)).integrable_indicator (box_ms _),
      a'.integrable_indicator (s _)⟩

  have B : ∀ᶠ x in joint, ∀ᵐ y ∂ν, ‖Even.gap F a x y‖ ≤ C/(-a)^2 * ‖Tilt.env y‖ := by
    filter_upwards [start,Wedge.ht.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)),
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
      rw [Even.gap,indicator_of_notMem j,indicator_of_mem m,zero_sub,div_eq_mul_inv,norm_mul,norm_neg]
      change _ ≤ C/(-a)^2 * ‖Tilt.env y‖
      exact (mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans
        (by rw [← mul_div_assoc,div_mul_eq_mul_div];exact div_le_div_of_nonneg_right l (by positivity))
    · rw [Even.gap,indicator_of_notMem j,indicator_of_notMem m,sub_self,zero_div,norm_zero]
      positivity

  unfold finishes
  filter_upwards [B.curry,self_mem_nhdsWithin] with h D hh
  let L (y : Times n) := ((Wedge.slice (a/h) n).indicator F y - F y)/(h:ℂ)^(3/2:ℂ)
  have t : Tendsto (fun d => ∫ y, Even.gap F a (h,d) y ∂ν) future (𝓝 (∫ y, L y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ D
      (Tilt.env_int.norm.const_mul (C/(-a)^2)) ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have j := z (h,d) ⟨hh,hd⟩
      exact ((j.1.sub j.2).div_const _).aestronglyMeasurable
    · filter_upwards [Tilt.support n] with y hy
      have k : ∀ᶠ b in future, ∀ j, y j ≤ b := by
        rw [eventually_all]
        exact fun j => (show ∀ᶠ b in future, b ∈ Ioo (y j) 0 from Ioo_mem_nhdsLT (hy j)).mono (fun _ d => d.1.le)

      refine tendsto_const_nhds.congr' ?_
      filter_upwards [k,self_mem_nhdsWithin] with d hd d'
      have j : y ∈ region d n := fun i _ => hd i
      have z : y ∈ box (R a (h,d)) n ↔ y ∈ Wedge.slice (a/h) n := by
        rw [Even.crop_eq ha (x:=(h,d)) ⟨hh,d'⟩]
        simp only [Tilt.cutAt,Wedge.slice,Set.mem_pi,mem_Icc,mem_Ici,hd,and_true]

      rw [Even.gap,indicator_of_mem j]
      by_cases m : y ∈ Wedge.slice (a/h) n
      · simp only [L,indicator_of_mem m,indicator_of_mem (z.mpr m)]
      · simp only [L,indicator_of_notMem m,indicator_of_notMem (mt z.mp m)]
  refine ⟨_,t.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hx : 0<(h,d).1 ∧ (h,d).2<0 := ⟨hh,hd⟩
  unfold Even.gap
  rw [integral_div,integral_sub (z _ hx).1 (z _ hx).2,integral_indicator (box_ms _),
    integral_indicator (s _)]
  simp only [ν,Tilt.cut_eq,Tilt.open_at _ hx.2]
end MWZ.Inner
