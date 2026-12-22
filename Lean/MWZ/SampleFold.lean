module
public import MWZ.SamplePacket
/-! Fold the two opposite late powers only after summing the rerouted assignments, then add the ordered part. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

def factors (K : Mom) :=
  ∑ q : Bool, ∑ u : Bool, Join.packet p u (rawAt w p (K 0) (K 1) q) *
    Switch.fold w p δ (K 2) (K 3) (!q) (!u)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12500 in
theorem regroup (K : Mom) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    (∑ u : Bool, piece w p 0 δ K 1 false u) = factors w p δ K := by
  simp only [factors,← left_total,Switch.fold,leftAt,Tilt.sumEnd,piece,entry,collapsed,attach,Window.plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    flipAt,decide_eq_true ord,decide_eq_false ord.not_gt,
    add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero,zero_add,mul_add,add_mul]
  simp only [ord,ord.not_gt,decide_true,decide_false,forward,reversed,Bool.not_false,Bool.not_true]
  ac_rfl

theorem anchor (K : Mom) {h : ℝ} (hh : 0<h)
    (ord : mag (Span.change K h 0)+mag (Span.change K h 1) <
           mag (Span.change K h 2)+mag (Span.change K h 3)) :
    independent (Span.phys w hh) p 0 (δ/h) (Span.change K h) = Join.integral w p K δ h := by
  rw [independent,regroup _ _ _ _ ord,sequence_eq _ _ _ _ ord,
    Join.integral,Join.part,Join.orderedSum,dite_eq_left hh,dite_eq_left hh]
  rfl

end MWZ.Sample
