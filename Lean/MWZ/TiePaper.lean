module
public import MWZ.TieShared
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Compare both sectors at the same reference phase with the synchronized TeX expression. Strict ordering is required for the assignment of the two damping rates. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open Clock.Paper
variable (p : Model) (hp : 0<p.l) {k r s h x δ : ℝ} (hk : 0<k) (hr : 0<r)
  (hs : 0<s) (hh : 0<h) (kr : k<r/h) (hd : 0<δ) (hx : 0<x)
variable (ha : p.α≠0)
def printed (k r s h : ℝ) :=
  (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ)

include hp hk hr hs hh kr ha in
theorem paper :
    total p k r s h = printed p k r s h - Trace.harmonics p (Span.change (Geometry.quad k r 0) h) := by
  obtain ⟨j,_,_,_,l,_⟩ := quad hk hr
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := quad hk (div_pos hr hh)
  let B := Geometry.quad k (r/h) 0
  have d := Local.sum_paper p (B 1) (B 3) s
  unfold Moving.paper at d
  dsimp only [B] at d
  rw [a,b] at d
  rw [total,(total_limit p hp hk hr hs hh kr ha).limUnder_eq,compare p hp hk hr ha hh kr.le,
    exact_scale p _ j l hh,printed,d]
  abel

include hp hk hr hs hh kr ha in
theorem special (hc : p.c=1) : total p k r s h = printed p k r s h := by
  obtain ⟨j,_,_,_,l,_⟩ := quad hk hr
  rw [paper p hp hk hr hs hh kr ha,Trace.zero p (Span.change (Geometry.quad k r 0) h)
    j (Mean.pos hh l) hc,sub_zero]

include hp hk hr hs ha in
theorem discrepancy (hc : 0<p.c) (hn : p.c<1) (z : ℂ) :
    ¬ Tendsto (fun h : ℝ => (printed p k r s h - total p k r s h) / (h:ℂ)^(9/2:ℂ))
      pos0 (𝓝 z) := by
  intro t
  obtain ⟨j,_,_,_,l,_⟩ := quad hk hr
  apply Spectrum.distinct p (Geometry.quad k r 0) j l hp ha hc hn z
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk)] with h hx
  have g : k<r/h := (lt_div_iff₀ hx.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hx.2))
  rw [paper p hp hk hr hs hx.1 g ha,sub_sub_cancel,exact_scale p _ j l hx.1,
    mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne')))]

end MWZ.Tie

