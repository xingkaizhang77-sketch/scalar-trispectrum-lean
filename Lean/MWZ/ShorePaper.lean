module
public import MWZ.ShoreSamples
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Removing the late surface before demodulation gives the same waveform and the same finite difference. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (hp : 0<p.l) {k r s h δ : ℝ} (hk : 0<k) (hr : 0<r)
  (hs : 0<s) (hh : 0<h) (kr : k<r/h) (hd : 0<δ) (hd' : δ≤1)

def reading (k r s h δ : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * lateRead p k r s δ h + Tie.farRead p k r s δ h

def total (k r s h : ℝ) := limUnder pos0 (reading p k r s h)

include hp hk hr hs hd hd' in
theorem same (h : ℝ) : lateRead p k r s δ h = Tie.localRead p k r s δ h := by
  rw [rebuild p hp hk hr hs hd hd',Tie.local_read p hp hk hr hs hd hd',Tie.delayed,
    (Tie.surface p hp hk hr hd hd' h).limUnder_eq]

include hp hk hr hs hh kr in
theorem agreement (ha : p.α≠0) :
    Tendsto (reading p k r s h) pos0 (𝓝 (Tie.total p k r s h)) := by
  have d := Tie.total_limit p hp hk hr hs hh kr ha
  rw [Tie.total,d.limUnder_eq]
  apply d.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  rw [reading,same p hp hk hr hs he.1 he.2.le]

include hp hk hr hs hh kr in
theorem paper (ha : p.α≠0) :
    total p k r s h = Tie.printed p k r s h - Trace.harmonics p (Span.change (Geometry.quad k r 0) h) := by
  rw [total,(agreement p hp hk hr hs hh kr ha).limUnder_eq,Tie.paper p hp hk hr hs hh kr ha]

include hp hk hr hs hh kr in
theorem endpoints (ha : p.α≠0) (hc : p.c=0 ∨ p.c=1) :
    total p k r s h = Tie.printed p k r s h := by
  rw [total,(agreement p hp hk hr hs hh kr ha).limUnder_eq]
  rcases hc with e|e
  · rw [Tie.paper p hp hk hr hs hh kr ha]
    simp [Trace.harmonics,Trace.mode,Flux.strength,e,pinch]
  exact Tie.special p hp hk hr hs hh kr ha e
end MWZ.Shore
