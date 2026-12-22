module
public import MWZ.TraceAttach
/-! Exact split of all ordered terms on a common finite interval and
evaluation of the separated homogeneous contribution. -/
open Complex Set Filter Clock Clock.Bulk Clock.Bulk.SK MWZ.Window.Late
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Order
variable (p : Model) (K : Mom) (hi : 0 < mag (K 0)) (hj : 0 < mag (K 1))
    (hk : 0 < mag (K 2)) (hl : 0 < mag (K 3))

def other (w : Cutoffs) :=
  ∑ q : Bool, ∑ z : Tag, outsideTag w p (K 2) (K 3) (!q) z (residual p hi hj q w)

def signal (a : ℝ) (w : Cutoffs) :=
  Flux.combine p.m (fun q => Flux.atStart p hj q a) (fun b => Local.fp p (K 2) (K 3) b w)

include hk hl in
theorem ordered (w : Cutoffs) (eq : mag (K 0) = mag (K 1)) :
    orderedRest w p K = other p K hi hj w - signal p K hj w.a w := by
  simp only [orderedRest,Order.entry,other,signal,Flux.combine,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  have e (v : ℝ) : Flux.atStart p hj q w.a false v = -Flux.atStart p hj q w.a true v := by
    simp [Flux.atStart,Flux.spread,Moving.phase,MWZ.sign]
  simp only [outer w p hi hj q hk hl _ eq,Finset.sum_sub_distrib,product w p q _ hk hl e]

include hl in
theorem read (eq : mag (K 2) = mag (K 3)) (hz : K 2 + K 3 = 0) (a : ℝ) :
    Reads (signal p K hj a) (Flux.afterLate p K hj a) := by
  have t (q : Bool) := Flux.read_right p.m (Flux.atStart p hj q a)
    (Y := Local.fp p (K 2) (K 3) (!q)) (B := Moving.out p (K 3) (!q)) (Local.read_fp p _ _ (!q) hl eq hz)
  unfold MWZ.Trace.signal
  simp only [Flux.afterLate,Flux.combine,Fintype.sum_bool]
  exact (t true).add (t false)

def mode (u : Bool) :=
  Flux.envelope (mag (K 1)) * Flux.envelope (mag (K 3)) *
    (↑(mag (K 3) / mag (K 1):ℝ):ℂ)^(-ix (p.l-index p.m u)) * Flux.strength p (index p.m u)

def harmonics := ∑ u : Bool, (mode p K u + conj (mode p K u))

include hl in
theorem evaluation (eq : mag (K 2) = mag (K 3)) (hz : K 2 + K 3 = 0) (hlam : 0 < p.l) :
    (∀ a : ℝ, Reads (signal p K hj a) (Flux.afterLate p K hj a)) ∧
    Tendsto (Flux.afterLate p K hj) atBot (𝓝 (harmonics p K)) := by
  refine ⟨read p K hj hl eq hz,?_⟩
  have e : harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p hj hl]
    simp only [harmonics,mode,Flux.exact_phase p hj hl]
  rw [e]
  exact Flux.read_past p K hj hlam

include hj hl in
theorem nonzero (hlam : 0 < p.l) (hα : p.α ≠ 0) (hc : 0 < p.c) (h1 : p.c < 1)
    (u : Bool) : mode p K u ≠ 0 := by
  have g := Flux.survives p u hj hl hlam hα hc h1
  rw [Flux.exact_phase p hj hl] at g
  exact g

include hj hl in
theorem zero (h1 : p.c=1) : harmonics p K=0 := by
  have g := Flux.vanish_one p K h1
  rw [Flux.pair p hj hl] at g
  simpa only [harmonics,mode,Flux.exact_phase p hj hl] using g
end MWZ.Trace
