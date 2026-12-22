module
public import MWZ.ShorePaper
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The finite difference has two nonzero mode coefficients for interior couplings and disappears at leading order in the large-parameter expansion. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open Clock.Paper
open MWZ.Surface (ray)
variable (p : Model) (hp : 0<p.l) {k r s h x δ : ℝ} (hk : 0<k) (hr : 0<r)
  (hs : 0<s) (hh : 0<h) (kr : k<r/h) (hd : 0<δ) (hx : 0<x)
variable (ha : p.α≠0)

include hp hk hr hs hh kr ha in
theorem both_orders (ord : k≤r) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    Shore.total p k r s h = Inner.signal p k r h s := by
  rw [Shore.paper p hp hk hr hs hh kr ha]
  exact ((Inner.paper p hk hr ord hp ha g pot hg h hh kr.le).2 s hs).symm

include hp hk hr hs hh kr ha in
theorem interior (hc : 0<p.c) (hn : p.c<1) :
    let K := Span.change (Geometry.quad k r 0) h
    Shore.total p k r s h = Tie.printed p k r s h -
      Spectrum.oscillation K p.α p.Λ p.c p.l p.m ∧
    ∀ u : Bool, Trace.mode p K u ≠ 0 := by
  intro K
  obtain ⟨j,_,_,_,l,_⟩ := quad hk hr
  exact ⟨(Shore.paper p hp hk hr hs hh kr ha).trans
    (congrArg (fun v => Tie.printed p k r s h - v) (Spectrum.restore K p ha)),
    Trace.nonzero p K j (Mean.pos hh l) hp ha hc hn⟩

include hk hr hs hh kr ha in
theorem large (hl : p.m<p.l) :
    Tendsto (fun n : ℝ => (n:ℂ) * (Shore.total (ray p n) k r s h -
      TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r/h+r/h) (k*k*(r/h)*(r/h))))
      atTop (𝓝 0) := by
  have a : 0<p.m := Action.mu_pos p.principal
  have b := div_pos hr hh
  let K := Span.change (Geometry.quad k r 0) h
  obtain ⟨j,_,_,_,l,_⟩ := quad hk hr
  apply (Spectrum.comparison K j (Mean.pos hh l) p.α p.c p.scale_pos a hl hk hk b b hs).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  obtain ⟨A,B,C,L,M⟩ := Surface.values p hn
  have f : (ray p n).α ≠ 0 := A.symm ▸ ha
  rw [Shore.paper (ray p n) (L.symm ▸ mul_pos hn (a.trans hl)) hk hr hs hh kr f,Tie.printed,
    Spectrum.restore _ _ f,A,B,C,L,M]
end MWZ.Shore
