module
public import MWZ.WedgeCompare
/-! Signed finite-mass local signal with the physical future limit taken before extracting the ratio harmonics. The two orderings of the residual are kept distinct. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hj : 0<mag (K 1))
  (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1))
  (hz : K 0+K 1=0) (eq : mag (K 2) = mag (K 3)) (z : K 2+K 3=0) (hp : 0<p.l)
include hj hk hl al eq z hp

theorem contrast (x : ℝ) :
    Evaluates (observe p (transfer p K) x) ((x:ℂ)^(9/2:ℂ) * released p K x) := by
  rw [← spectrum p K]
  apply evaluate p hk hl eq z _ (flux p K hj) _ (fun b r => read_edge p b r K hj hp)
  intro d hd hd' a ha h hh
  simp only [move_eq _ _ _ hj hk hl al hh]
  exact first p hk hl hd hd' ha (surface p K hj ha al) hh

include hz

theorem common (hα : p.α ≠ 0) (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    Evaluates (observe p (factored p K) h)
      (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) -
        (h:ℂ)^(9/2:ℂ) * released p K h) := by
  rw [← Join.compare p K hj hl hα hh hr]
  change Evaluates _ ((h:ℂ)^(9/2:ℂ) * synthesis p (answer p K (earlier p K)) h)
  apply evaluate p hk hl eq z _ (frozen p K) _ (fun b r => read_direct p b r K hj hp al hz)
  intro d hd hd' a ha x hx
  simp only [factor_eq _ _ _ hk hl hx]
  exact first p hk hl hd hd' ha (base_end p K hj ha al hz hp) hx

theorem separate_arms (hα : p.α ≠ 0) (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    Evaluates (observe p (subtracted p K) h)
      (Local.printedLocal p (mag (K 1)) (mag (K 3)/h)) := by
  have f : (h:ℂ)^(9/2:ℂ) * synthesis p (answer p K (earlier p K + residue p K)) h =
      Local.printedLocal p (mag (K 1)) (mag (K 3)/h) := by
    rw [total,mul_add,Join.compare p K hj hl hα hh hr,sub_add_cancel]
  rw [← f]
  apply evaluate p hk hl eq z _ (fun a => frozen p K a + flux p K hj a) _
    (fun b r => (read_direct p b r K hj hp al hz).add (read_edge p b r K hj hp))
  intro d hd hd' a ha x hx
  simp only [sub_eq _ _ _ hj hk hl al hx]
  exact first p hk hl hd hd' ha (finite_end p K hj ha al hz hp) hx

end MWZ.Wedge
