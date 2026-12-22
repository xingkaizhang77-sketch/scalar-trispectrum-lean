module
public import MWZ.OrderSwitch
/-! A local term is a sum over the same seven physical choices at
each end, in both charge orientations. Keep each weight and placement. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
variable (w : Cutoffs) (p : Model)
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 9500 in
theorem reverse_ledger {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (hm : K 0+K 1+(K 2+K 3)=0) (ord : mag (K 2)+mag (K 3)<mag (K 0)+mag (K 1)) :
    timeOrder w p K = entry w p (mirror K) (earlierEnd w p (mirror K)) := by
  rw [all_routes w p hd hk hm]
  simp only [entry,show mirror K 0 = K 2 by rfl,show mirror K 1 = K 3 by rfl,
    show mirror K 2 = K 0 by rfl,show mirror K 3 = K 1 by rfl,earlierEnd,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    collapsed,attach,plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,route,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_bool,inside,outsideTag,run,decide_eq_true ord,decide_eq_false ord.not_gt,
    ite_true,Bool.false_eq_true,ite_false,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero]
  simp only [ord,ord.not_gt,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
  ac_rfl

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 9500 in
theorem tie_ledger {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (hm : K 0+K 1+(K 2+K 3)=0) (ord : mag (K 0)+mag (K 1)=mag (K 2)+mag (K 3)) :
    timeOrder w p K + tie w p 1 K = entry w p K (earlierEnd w p K) := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  have f := not_lt.mpr ord.le
  have g := not_lt.mpr ord.ge
  have z (q : Bool) :
      tensor (D3 w p 1 (K 2) (K 3) q) (H4 w p 1 (K 0) (K 1) (!q)) false -
      tensor (D3 w p 1 (K 2) (K 3) q) (H4 w p 1 (K 0) (K 1) (!q)) true =
      ∑ x : Option Bool, ∑ y : Bool, (
        (against w (Split.direct p (K 2) (K 3) q x) 0 (act w p.m (Split.mixed p (K 0) (K 1) (!q) y) 0) -
         against w (Split.mixed p (K 0) (K 1) (!q) y) 0 (act w p.m (Split.direct p (K 2) (K 3) q x) 0)) +
        (against w (Split.direct p (K 2) (K 3) q x) 0 (act w p.m (Split.mixed p (K 1) (K 0) (!q) y) 0) -
         against w (Split.mixed p (K 1) (K 0) (!q) y) 0 (act w p.m (Split.direct p (K 2) (K 3) q x) 0))) := by
    have r (x : Option Bool) (y : Bool) := switched w p (K 2) (K 3) (K 0) (K 1) q x y (h 1 (by decide))
    have s (x : Option Bool) (y : Bool) := switched w p (K 2) (K 3) (K 1) (K 0) q x y (h 0 (by decide))
    simp only [D3,H4,tensor_add,add_tensor,← r,← s,Fintype.sum_bool,Fintype.sum_option]
    abel
  rw [all_routes w p hd hk hm]
  simp only [tie,z,entry,earlierEnd,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    collapsed,attach,plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,route,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_bool,inside,outsideTag,run,decide_eq_false f,decide_eq_false g,
    Bool.false_eq_true,ite_false,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero]
  simp only [f,g,decide_false,Bool.false_eq_true,ite_false]
  abel

end MWZ.Order
