module
public import MWZ.ReturnPacket
/-! Separate the finite term from eliminating the mixed vertex from the one from changing field variables. Both are compared at the same complex power, before taking real parts. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) (K : Mom) (u : Bool)

def cost (p : Model) := ix ((1-p.c)*p.l)
def later := sumAt (index p.m (!u)) (Moving.out p (K 3) true)
def adjustment :=
  Fields.shiftAt p (mag (K 1)) (index p.m u) * later p K u

lemma source_ratio (k v : ℝ) (a : Bool) :
    Δ v * Flux.residue p k false a v = cost p * Fields.extra p k a v := by
  have hm := delta_ne v
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [Flux.residue,Flux.spread,Fields.extra,Fields.scaleF,multiplier,pinch,cost,
    ofReal_mul,ofReal_sub,ofReal_one,ix]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma radial (v : ℝ) : Δ v - cost p ≠ 0 := by
  intro e
  have a := congrArg re e
  norm_num [Δ,cost,ix] at a

variable (h1 : 0 < mag (K 1)) (h3 : 0 < mag (K 3))
include h1 h3
theorem ratio :
    Δ (index p.m u) * Trace.mode p K u = cost p * adjustment p K u := by
  unfold Trace.mode
  rw [← Flux.exact_phase p h1 h3 u,Flux.amplitude,Flux.join,adjustment,later,Flux.index_not,
    ← mul_assoc, mul_left_comm _ (-1 / _) _,source_ratio,Fields.extra_eq]
  have hv := ofReal_ne_zero.mpr (Moving.ne p (Flux.index_sq u p))
  field_simp

theorem distinct (hl : 0<p.l) (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1) :
    Trace.mode p K u ≠ adjustment p K u := by
  intro e
  have g := ratio p K u h1 h3
  rw [←e] at g
  exact mul_ne_zero (radial p (index p.m u)) (Trace.nonzero p K h1 h3 hl ha hc hn u)
    (by rw [sub_mul, g, sub_self])

theorem reduced :
    Join.packet p u (Moving.out p (K 1) false) * later p K u -
      Cross.amplitudes p K false u = Trace.mode p K u := by
  unfold Trace.mode
  rw [← Flux.exact_phase p h1 h3 u,Flux.amplitude,Flux.join,(Arm.both p K false u).2,
    Arm.insertion,Arm.wronskian,later, Flux.index_not]
  simp only [Flux.residue,Flux.spread,pinch,Bool.not_false]
  ring
end MWZ.Return
