module
public import MWZ.InclineMix
/-! Replace the earlier mixing moments in the ordered homogeneous contribution by tilted integrals. The other endpoint is still the evaluated hard vertex. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed MWZ.Probe
open Clock.Paper
variable (p : Model) (K : Mom) (hj : 0 < mag (K 1)) (hr : 0 < mag (K 3))

def correction (A : Angles) (a b : ℝ) :=
  Flux.combine p.m (fun q => Flux.spread p (delta p hj q A a b)) (Moving.out p (K 3))

variable {ι : Type} {f : Filter ι} {a b : ι → ℝ} {A : ι → Angles} (ha : Tendsto a f atBot)
    (hb : Tendsto b f atTop) (hA : ∀ q y s, ∀ᶠ i in f, A i q y s ∈ angles)
include ha hb hA hr in
theorem difference (hp : 0<p.l) :
    Tendsto (fun i => correction p K hj (A i) (a i) (b i)) f (𝓝 (Trace.harmonics p K)) := by
  have e : Trace.harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p hj hr]
    simp only [Trace.harmonics,Trace.mode,Flux.exact_phase p hj hr]
  rw [e]
  exact Flux.transfer p.m (fun i q => Flux.spread p (delta p hj q (A i) (a i) (b i)))
    (Flux.residue p (mag (K 1))) (Moving.out p (K 3))
    (fun q s u => residue p hj q ha hb hA hp s (index p.m u))

variable {k r h s : ℝ}
lemma left_leg (hk : 0<k) (hr : 0<r) (h : ℝ) :
    0 < mag ((Span.change (Geometry.quad k r 0) h) 1) := by
  obtain ⟨_,x,_,_⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  change 0 < mag (Geometry.quad k r 0 1)
  exact lt_of_lt_of_eq hk x.symm

include ha hb hA in
theorem paper (hk : 0<k) (hv : 0<r) (kr : k≤r) (hp : 0<p.l) (hα : p.α≠0)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hh : 0<h) (le : k≤r/h) (hs : 0<s) :
    Tendsto (fun i => correction p (Span.change (Geometry.quad k r 0) h)
      (left_leg hk hv h) (A i) (a i) (b i)) f
      (𝓝 ((TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ) -
        Inner.signal p k r h s)) := by
  obtain ⟨_,_,_,x⟩ := Geometry.lengths hk hv (left_mem_Icc.mpr (lt_min hk hv).le)
  have pos : 0 < mag ((Span.change (Geometry.quad k r 0) h) 3) := by
    apply Mean.pos hh
    exact lt_of_lt_of_eq hv x.symm
  rw [(Inner.paper p hk hv kr hp hα g pot hg h hh le).2 s hs,sub_sub_cancel]
  exact difference p _ _ pos ha hb hA hp
end MWZ.Incline
