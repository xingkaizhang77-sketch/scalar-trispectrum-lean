module
public import MWZ.MeanSource
/-! Use the Abel prescription on BOTH windows for the equal-time term. -/
open Complex Set Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Local MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q : Bool)

lemma source (y : Bool) (v : ℝ) : Safe (fun a => Flux.value p hj q y a v) := by
  let H := vacuumAt p hj
  have hm := (Action.mu_pos p.principal).ne'
  have a := coefficient H.kernel.hv hm (regular p _ _ _ true) (Flux.quad_source p q y (mag j) true)
  have b := coefficient H.free hm (regular p _ _ _ false) (Flux.quad_source p q y (mag j) false)
  exact ((a.scale _).sub (b.scale _)).scale _

lemma side (b : Bool) (v : ℝ) :
    Safe (fun a => Flux.atStart p hj q a b v) := by
  let c := Moving.phase b * multiplier p / (2*Δ v) * 2
  have e : (fun a => Flux.atStart p hj q a b v) = fun a =>
      c * (Flux.value p hj q true a v + Flux.value p hj q false a v) := by
    funext a
    simp only [Flux.atStart,Flux.spread,pinch,c,div_eq_mul_inv]
    ring
  rw [e]
  exact ((source p hj q true v).add (source p hj q false v)).scale _

theorem from_past (hlam : 0 < p.l) :
    SideReads (fun w => Flux.atStart p hj q w.a) (Flux.residue p (mag j) q) p.m :=
  fun b u => (side p hj q b (index p.m u)).read (Flux.past p hj q b hlam _)

variable (K : Mom)
theorem both (h1 : 0 < mag (K 1)) (h3 : 0 < mag (K 3))
    (e : mag (K 2) = mag (K 3)) (z : K 2 + K 3 = 0) (hlam : 0 < p.l) :
    Double (fun l r => Trace.signal p K h1 l.a r) (Trace.harmonics p K) := by
  have a (u : Bool) := both_products (from_past p h1 u hlam)
    (Y := Local.fp p (K 2) (K 3) (!u)) (B := Moving.out p (K 3) (!u))
    (read_fp p _ _ (!u) h3 e z) false
  have f : Trace.harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p h1 h3]
    simp only [Trace.harmonics,Trace.mode,Flux.exact_phase p h1 h3]
  rw [f]
  simp only [Trace.signal,Flux.combine,Flux.total,Fintype.sum_bool]
  exact (a true).add (a false)
end MWZ.Mean
