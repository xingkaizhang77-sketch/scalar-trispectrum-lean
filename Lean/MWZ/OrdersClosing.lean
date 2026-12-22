module
public import MWZ.OrdersJunction
import all MWZ.CutTurn
import all Clock.CommonLate
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Moving MWZ.Window MWZ.Window.Split

variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q a : Bool) {v : ℝ}
    (hv : v^2=p.m^2)
include hv
lemma paired (y : Bool) :
    Stable (fun w => localEdge w p hj q y true v w.b - localEdge w p hj q y false v w.b) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := Moving.ne p hv
  have u := free_control V.free hn (-1)
  have z := free_control V.negative hn (-1)
  have t := CommonLate.decay (mag j) v
  obtain ⟨_,l⟩ := source_start p q y true V.negative V.negData
  obtain ⟨_,k⟩ := source_start p q y false V.free V.posData
  have g := source_ok p (mag j) q y true
  have h := source_ok p (mag j) q y false
  have gain := (moving_turn V.negative hn g u.1 t.1 l).sub (moving_turn V.free hn h z.1 t.1 k)
  have loss := (moving_turn V.negative hn g u.2 t.2 l).sub (moving_turn V.free hn h z.2 t.2 k)
  have e : Stable (CommonLate.edge V.kernel (Split.source p (mag j) q y true)
      (Split.source p (mag j) q y false)) 0 := by
    have n := gain.sub loss
    simp only [sub_zero] at n
    apply n.congr
    intro w _
    rw [CommonLate.edge_eq,sub_mul,sub_mul];rfl
  have r := Stable.future (contact_decay (Split.freq p q) (mag j) v)
  have o := e.add (r.scale (if y then srcCoef p q y/2 else 0))
  rw [mul_zero,add_zero] at o
  apply o.congr
  intro w _
  unfold V
  rw [←at_turn p hj q y hv]
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true] <;> ring

lemma drop (y : Bool) :
    Stable (fun w => sides w p hj q y a v - Moving.last p j q y v w) 0 := by
  cases a
  · have b := (past_edge p hj q y hv false).scale (-1)
    rw [mul_zero] at b
    apply b.congr
    intro w _
    rw [endpoints,Moving.last,dite_eq_left hj]
    ring
  · have b := (paired p hj q hv y).sub (past_edge p hj q y hv true)
    rw [sub_zero] at b
    apply b.congr
    intro w _
    rw [endpoints,Moving.last,dite_eq_left hj];ring

include hj in
lemma edge (eq : mag i=mag j) :
    Stable (fun w => edgePart w p i j q a v - common p i j q a v w) 0 := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have d {k : Vec} (h : 0 < mag k) :=
    (drop p h q a hv true).add (drop p h q a hv false)
  have t := ((d hj).add (d hi)).scale (-(Moving.phase a * multiplier p)/(2*Δ v))
  rw [zero_add,zero_add,mul_zero] at t
  apply t.congr
  intro w _
  simp only [edgePart,oneSide,dite_eq_left hj,dite_eq_left hi,common,Moving.phase,pinch]
  ring
end MWZ.Orders
