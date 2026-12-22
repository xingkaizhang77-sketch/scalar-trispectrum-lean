module
public import MWZ.TieRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Nonlocal branch sum for the same two vertex damping rates as in the local calculation. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Window.Late
variable (W : Cutoffs) (p : Model) (K : Mom) (e δ s : ℝ)

def bothEnds (e δ s : ℝ) :=
  ∑ i : Bool, ∑ q : Bool, (amp s p.m true i * amp s p.m false i) *
    (Switch.fold W p e (K 0) (K 1) q i * Switch.fold W p (e+δ) (K 2) (K 3) (!q) i)

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 12500 in
lemma fold_all (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    Sample.bothSoft W p e δ K s = bothEnds W p K e δ s := by
  rw [Sample.bothSoft,bothEnds]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Switch.fold,Tilt.sumEnd,Sample.piece,Sample.entry,collapsed,attach,Window.plain,pairB,
    pairC,choicesB,choicesC,bits,chargedChoices,List.map_append,List.sum_append,List.flatMap_cons,
    List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.sum_cons,
    List.sum_nil,Item.reroute,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    Bool.not_true,Bool.not_false,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    flipAt,decide_eq_true ord,decide_eq_false ord.not_gt,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero,zero_add,mul_add,add_mul]
  simp only [ord,ord.not_gt,decide_true,decide_false,Sample.pair,Sample.first,Sample.last,ite_true,
    Bool.false_eq_true,ite_false,joinedAt,Switch.sum_signed]
  ac_rfl

end MWZ.Tie

