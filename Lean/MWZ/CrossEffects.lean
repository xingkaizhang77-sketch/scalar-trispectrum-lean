module
public import MWZ.CrossPaper
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.Pure MWZ.LogPlane MWZ.Spectrum MWZ.Probe MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Late
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (ha : p.α≠0)
open Clock.Paper

include ht hk hr hs hh kr ha
include hp in
theorem sectors :
    (h:ℂ)^(9/2:ℂ) * lateRead θ p k r s h =
      Local.printedLocal p k (r/h) - Trace.harmonics p (Span.change (Geometry.quad k r 0) h) ∧
    Tendsto (fun x => Pure.result (frame (-1) (h*x)) θ p k (r/h) s 0 true)
      pos0 (𝓝 (Moving.a24 p.α p.Λ p.c p.l p.m k (r/h) s : ℂ)) := by
  refine ⟨?_,(Pure.Far.late p hp ht hk kr hs ha).comp (Spectrum.shrink hh)⟩
  obtain ⟨j,_,_,_,l,_,_,a,b⟩ := Tie.quad hk hr
  rw [rebuild ht p hp hk hr hs,Join.compare p (Geometry.quad k r 0) j l ha hh (by rw [a,b];exact kr.le),
    a,b,exact_scale p _ j l hh]

include hp in
theorem shore : waveform θ p k r s h = Shore.total p k r s h :=
  (same ht p hp hk hr hs hh kr ha).trans (Moment.shore ht p hp hk hr hs hh kr ha)

include hp in
theorem interior (hc : 0<p.c) (hn : p.c<1) :
    let K := Span.change (Geometry.quad k r 0) h
    waveform θ p k r s h = Tie.printed p k r s h -
      Spectrum.oscillation K p.α p.Λ p.c p.l p.m ∧
    ∀ u : Bool, Trace.mode p K u ≠ 0 := by
  rw [shore ht p hp hk hr hs hh kr ha]
  exact Shore.interior p hp hk hr hs hh kr ha hc hn

include hp in
theorem endpoints (hc : p.c=0 ∨ p.c=1) :
    waveform θ p k r s h = Tie.printed p k r s h := by
  rw [shore ht p hp hk hr hs hh kr ha,Shore.endpoints p hp hk hr hs hh kr ha hc]

theorem large (hl : p.m<p.l) :
    Tendsto (fun n : ℝ => (n:ℂ) * (waveform θ (Surface.ray p n) k r s h -
      TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r/h+r/h) (k*k*(r/h)*(r/h))))
      atTop (𝓝 0) := by
  apply (Shore.large p hk hr hs hh kr ha hl).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  obtain ⟨A,_,_,L,_⟩ := Surface.values p hn
  have f : (Surface.ray p n).α ≠ 0 := A.symm ▸ ha
  have u : 0<p.m := Action.mu_pos p.principal
  rw [shore ht (Surface.ray p n) (L.symm ▸ mul_pos hn (u.trans hl)) hk hr hs hh kr f]



end MWZ.Cross
