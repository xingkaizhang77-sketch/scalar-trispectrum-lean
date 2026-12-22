module
public import MWZ.ExchangeSqueezedPathLateDCT

/-! Real-axis late interval of the charged, nonderivative direct terms
of B and C. Both orders of taking the soft limit and removing the
regulator agree. Joint paths with nonnegative damping are included. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad

structure Report (p : Model) (a : Bool) (v : ℝ)
    (fixed : ℝ → Wave) (moving : ℝ → ℝ → Wave) : Prop where
  release : ∀ q, 0<q → Tendsto (fun e => interval (fixed e) (fun t => centered p a t q))
    pos0 (𝓝 (interval (fixed 0) (fun t => centered p a t q)))
  project : ∀ w, Tendsto (fun e => interval (fixed e) (Attach.wave p w)) pos0
    (𝓝 (interval (fixed 0) (Attach.wave p w)))
  residual : Tendsto (fun q => interval (moving q 0) (fun t => centered p a t q) -
    interval (moving q 0) (paired p v q)) pos0 (𝓝 0)
  coefficient : ∀ w, Tendsto (fun q => interval (moving q 0) (Attach.wave p w)) pos0
    (𝓝 (interval (fixed 0) (Attach.wave p w)))
  joint : ∀ E, Tendsto E pos0 (𝓝 0) → (∀ᶠ q in pos0, 0≤E q) →
    (Tendsto (fun q => interval (moving q (E q)) (fun t => centered p a t q) -
      interval (moving q (E q)) (paired p v q)) pos0 (𝓝 0)) ∧
    ∀ w, Tendsto (fun q => interval (moving q (E q)) (Attach.wave p w)) pos0
      (𝓝 (interval (fixed 0) (Attach.wave p w)))

variable {p : Model} {P : Bool → Wave} {v R Y Z : ℝ} {r y z : ℝ → ℝ}
  (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2) (a : Bool)

include hp ha hv
lemma complete {H : ℝ → Wave} {M : ℝ → ℝ → Wave}
    (fixed : Tests H (H 0))
    (moving : ∀ E, Tendsto E pos0 (𝓝 0) → (∀ᶠ q in pos0, 0≤E q) →
      Tests (fun q => M q (E q)) (H 0)) : Report p a v H M := by
  have n := moving (fun _ => 0) tendsto_const_nhds (.of_forall fun _ => le_rfl)
  exact ⟨fun _ hq => vary fixed (center hp ha a hq), fun w => vary fixed (wave p w),
    oscillations hp ha hv a n, fun w => vary n (wave p w),
    fun E de ne => ⟨oscillations hp ha hv a (moving E de ne),
      fun w => vary (moving E de ne) (wave p w)⟩⟩

theorem two_all (hr : 0<R) (hy : 0<Y) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) :
    Report p a v (ExchangeDirect.two p a R Y)
      (fun q => ExchangeDirect.two p a (r q) (y q)) := by
  apply complete hp ha hv a
  · exact testsT hr hy tendsto_const_nhds tendsto_const_nhds
      (show Tendsto (fun q => q) pos0 (𝓝 0) from nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with k hk using (show 0<k from hk).le) p a
  exact fun _ de ne => testsT hr hy dr dy de ne p a

theorem three_all (hr : 0<R) (hy : 0<Y) (hz : 0<Z)
    (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) (dz : Tendsto z pos0 (𝓝 Z)) :
    Report p a v (ExchangeDirect.three p a R Y Z)
      (fun q => ExchangeDirect.three p a (r q) (y q) (z q)) := by
  apply complete hp ha hv a
  · exact testsD hr hy hz tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (show Tendsto (fun q => q) pos0 (𝓝 0) from nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with k hk using (show 0<k from hk).le) p a
  exact fun _ de ne => testsD hr hy hz dr dy dz de ne p a

def Both (p : Model) : Prop :=
  ∀ v, v^2=p.m^2 → ∀ a : Bool,
    (∀ R Y, 0<R → 0<Y → ∀ r y, Tendsto r pos0 (𝓝 R) → Tendsto y pos0 (𝓝 Y) →
      Report p a v (ExchangeDirect.two p a R Y)
        (fun q => ExchangeDirect.two p a (r q) (y q))) ∧
    (∀ R Y Z, 0<R → 0<Y → 0<Z → ∀ r y z, Tendsto r pos0 (𝓝 R) →
      Tendsto y pos0 (𝓝 Y) → Tendsto z pos0 (𝓝 Z) →
      Report p a v (ExchangeDirect.three p a R Y Z)
        (fun q => ExchangeDirect.three p a (r q) (y q) (z q)))

omit hp hv in
theorem both (hl : 0<p.l) : Both p := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro v hv a
  exact ⟨fun _ _ hr hy _ _ dr dy => two_all hp ha hv a hr hy dr dy,
    fun _ _ _ hr hy hz _ _ _ dr dy dz => three_all hp ha hv a hr hy hz dr dy dz⟩

end MWZ.ExchangeLate
