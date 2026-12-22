module
public import MWZ.InnerRestore
/-! Successive readout of the local signal from the complete samples. Includes the previously checked nonlocal part at each reference phase. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

open MWZ.Spectrum MWZ.Wedge MWZ.Probe MWZ.Span MWZ.Order
variable (p : Model) {h : ℝ}
def scans (F : ℝ → Cutoffs → ℝ → ℂ) (x : ℝ) :=
   Join.avg (fun d w => (x:ℂ)^(9/2:ℂ) * Inner.recover p (F d) w.a x)

def result (k r x : ℝ) :=
  scans p (fun d w => Sample.scan w p k r d) x

def localLimit (k r x : ℝ) :=
  limUnder pos0 (fun e => limUnder pos0 (Inner.result p k r x e))

def signal (k r x s : ℝ) :=
  Inner.localLimit p k r x + Replay.nonlocalPart p (Geometry.quad k (r/x)) s

lemma read_value {k r : ℝ} {z : ℂ} (g : Evaluates (Inner.result p k r h) z) :
    Inner.localLimit p k r h = z := by
  obtain ⟨f,a,b⟩ := g
  apply Tendsto.limUnder_eq
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (a e he).limUnder_eq.symm

section
variable (K : Mom) (shi : 0<mag (K 0)) (shj : 0<mag (K 1)) (shk : 0<mag (K 2))
    (shl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    (eq : mag (K 2) = mag (K 3)) (z : K 2+K 3=0)
    (F : ℝ → Cutoffs → ℝ → ℂ)
    (hf : ∀ d, 0<d → ∀ᶠ h in pos0, ∀ w, F d w h = Join.integral w p K d h)
include shi hp shk shl shj al hz eq z hf
theorem average (hα : p.α ≠ 0) (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    Evaluates (scans p F h)
      (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) -
        (h:ℂ)^(9/2:ℂ) * released p K h) := by
  obtain ⟨L,M,N⟩ := Wedge.common p K shj shk shl al hz eq z hp hα hh hr
  refine ⟨L,fun e he => ?_,N⟩
  have he' := lt_min he one_pos
  have h1 := min_le_right e (1:ℝ)
  have same (w : Cutoffs) : Inner.recover p (F (min e 1)) w.a h =
      Join.rebuild p (before (factored p K (min e 1)) w.a) h :=
    (reconstruct p shi shj shk shl al hz hp w.ha he' h1 (F (min e 1)) (hf _ he') h).trans
      (Wedge.identify w p K shj shk shl al hz hp h he' h1).symm
  simpa only [Wedge.observe,scans,Join.avg,same] using M e he

end

open Clock.Paper
set_option maxHeartbeats 1600000 in
theorem paper {u v : ℝ} (hu : 0<u) (hv : 0<v) (uv : u≤v) (hp : 0<p.l) (hα : p.α≠0)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (x : ℝ) (hx : 0<x) (le : u≤v/x) :
    let K := Geometry.quad u v 0
    Evaluates (Inner.result p u v x) (Local.printedLocal p u (v/x) -
      (x:ℂ)^(9/2:ℂ) * released p K x) ∧
    (∀ s, 0<s → Inner.signal p u v x s =
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m u u (v/x) (v/x) s : ℂ) -
        Trace.harmonics p (Span.change K x)) := by
  intro K
  obtain ⟨Y,G⟩ := Geometry.realizable hu hv
  have m := Common.sorted_quad hu hv uv
  have f (i : Fin 4) : 0<mag (K i) := by
    have uu := Trace.pos G i i.isLt
    rw [m] at uu
    exact uu
  obtain ⟨_,a,_,b⟩ := Geometry.lengths hu hv (left_mem_Icc.mpr (lt_min hu hv).le)
  have t : mag (K 1) = u := a
  have y : mag (K 3) = v := b
  have i := Trace.aligned G
  have j := Surface.early G
  rw [m] at i j
  have l : mag (K 1) ≤ mag (K 3)/x := by rw [t,y]; exact le
  have g₃ := Inner.average p K (f 0) (f 1) (f 2) (f 3) i.1.1 j hp i.1.2 i.2 _
    (Wedge.samples p hu hv) hα hx l
  rw [t,y] at g₃
  refine ⟨g₃,fun s hs => ?_⟩
  have h₀ := Replay.evaluate p (Sample.wave p g pot hg hp hα hu hv uv hx le)
  rw [← Replay.combined p g pot hg hp hα hu hv uv hx le hs,Inner.signal,Replay.signal,h₀,
    Inner.read_value p g₃]


end MWZ.Inner
