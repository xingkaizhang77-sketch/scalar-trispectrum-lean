module
public import MWZ.SampleCompact
/-! The commutator is integrated on the more strongly damped side against the earlier side, including reversed three-vertex assignments. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

def sequence (K : Mom) :=
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ => Join.orderedAt w p q (K 0) (K 1) δ) z

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 9500 in
theorem sequence_eq (K : Mom) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    ordered w p 0 δ K = sequence w p δ K := by
  simp only [ordered,sequence,Join.orderedAt,Tilt.sumEnd,Order.inside,route,combine,
    Order.run,first,last,Tilt.off,collapsed,attach,Window.plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    flipAt,decide_eq_true ord,decide_eq_false ord.not_gt,
    ite_true,Bool.false_eq_true,ite_false,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero,zero_add]
  simp only [ord,ord.not_gt,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
  simp only [Tilt.off]
  ac_rfl

end MWZ.Sample
