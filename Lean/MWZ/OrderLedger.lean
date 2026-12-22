module
public import MWZ.OrderJump
/-! A local term is a sum over the same seven physical choices at
each end, in both charge orientations. Keep each weight and placement. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
abbrev Tag := (Option Bool) ⊕ (Bool × Bool)
variable (w : Cutoffs) (p : Model) (i j : Vec) (q : Bool)

def inside : Tag → Bool → Wave
  | .inl x => act w p.m (Split.direct p i j q x) 0
  | .inr (false,y) => act w p.m (Split.mixed p i j q y) 0
  | .inr (true,y) => act w p.m (Split.mixed p j i q y) 0

def outsideTag : Tag → (Bool → Wave) → ℂ
  | .inl x => against w (Split.direct p i j q x) 0
  | .inr (false,y) => against w (Split.mixed p i j q y) 0
  | .inr (true,y) => against w (Split.mixed p j i q y) 0

def entry (K : Mom) (X : Bool → Tag → Bool → Wave) :=
  ∑ b : Bool, ∑ x : Tag, ∑ z : Tag,
    outsideTag w p (K 2) (K 3) (!b) z (X b x)

def earlierEnd (K : Mom) := inside w p (K 0) (K 1)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 9500 in
theorem ledger {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (hm : K 0+K 1+(K 2+K 3)=0) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    timeOrder w p K = entry w p K (earlierEnd w p K) := by
  rw [all_routes w p hd hk hm]
  simp only [entry,earlierEnd,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    collapsed,attach,plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,route,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_bool,inside,outsideTag,run,decide_eq_true ord,decide_eq_false ord.not_gt,
    ite_true,Bool.false_eq_true,ite_false,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero]
  simp only [ord,ord.not_gt,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
  ac_rfl

def side (v : ℝ) : Tag → ℂ
  | .inl none => localCT p j q true v w
  | .inl (some _) => 0
  | .inr (false,y) => -Moving.phase true * multiplier p * pinch (Δ v) (last p j q y v w)
  | .inr (true,y) => -Moving.phase true * multiplier p * pinch (Δ v) (last p i q y v w)

lemma edge_eq (v : ℝ) :
    (∑ x : Tag, side w p i j q v x) = Local.edge p i j q w true v := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    side,Local.edge,common,pinch]
  ring

def rightValue (v : ℝ) : Tag → ℂ
  | .inl x => ∑ a, moment w (Split.direct p i j q x) 0 v a
  | .inr (false,y) => ∑ a, moment w (Split.mixed p i j q y) 0 v a
  | .inr (true,y) => ∑ a, moment w (Split.mixed p j i q y) 0 v a

lemma right_eq (v : ℝ) :
    (∑ z : Tag, rightValue w p i j q v z) = sumAt v (rawAt w p i j q) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,rightValue,
    show ∀ f : Signs 1 → ℂ, (∑ a, f a) = ∑ b : Bool, f ![b] from by intro f;rw [Late.splitSigns];simp only [Late.emptySigns];rfl,Late.split2,Fintype.sum_bool,sumAt,rawAt,triplet,pairMoment]
  abel

def field (x : Tag) : Bool → Wave := fun _ t => ∑ u : Bool,
  (deltaWeight p.m 1 u u * side w p i j q (index p.m u) x) *
    Bulk.power (Δ (index p.m (!u))) t

def edgeEnd (K : Mom) := field w p (K 0) (K 1)
end MWZ.Order
