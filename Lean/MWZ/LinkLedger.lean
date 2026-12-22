module
public import MWZ.LinkPlan
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
def free4 (k : Mom) :=
  (∀ i, i ∈ [0,1,2,3] → 0 < mag (k i)) ∧
  (∀ i, i ∈ [0,1,2,3] → ∀ j, j ∈ [0,1,2,3] → i ≠ j → 0 < mag (k i+k j))
lemma routes (X : Late.Legs) : free4 (mom X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have hqr : 0 < mag (X.q+X.r) := X.nonzero _ (by simp)
  have hqs : 0 < mag (X.q+X.s) := X.nonzero _ (by simp)
  have hrs : 0 < mag (X.r+X.s) := X.nonzero _ (by simp)
  constructor
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [mom, *]
  intro i hi j hj ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | (simp only [mom]; assumption) | (simp only [mom]; rwa [add_comm])

def canon (k : Mom) := mom (k 0) (k 1) (k 2) (k 3)
def validPlace (r : List ℕ) : Prop :=
  r.getD 0 0 ∈ [0,1,2,3] ∧ r.getD 1 1 ∈ [0,1,2,3] ∧ r.getD 2 2 ∈ [0,1,2,3] ∧
  r.getD 3 3 ∈ [0,1,2,3] ∧ r.getD 0 0 ≠ r.getD 1 1 ∧ r.getD 0 0 ≠ r.getD 3 3
instance (r) : Decidable (validPlace r) := by unfold validPlace; infer_instance

theorem configured : ∀ i ∈ ledger, validPlace i.place := by
  unfold ledger
  simp only [List.forall_mem_append]
  repeat' first | constructor | decide +kernel

lemma permitted (k : Mom) (hk : free4 k) (i : Item) (e : validPlace i.place) :
    i.d.regular (i.reroute k) := by
  rcases e with ⟨e0,e1,e2,e3,h1,h3⟩
  have a := hk.2 _ e0 _ e1 h1
  have b := hk.2 _ e0 _ e3 h3
  have c := hk.1 _ e1
  have d := hk.1 _ e2
  have f := hk.1 _ e3
  cases i.d <;> simp only [Pick.regular,Item.reroute,a,b,c,d,f,and_self,implies_true]

theorem read_canon (h : EOM M g pot f v₀) (w : Cutoffs) (k : Mom) (z : Bool)
    (x : Pick) (r : x.regular k) :
    x.start w M (f 0) k z = x.start w M (f 0) (canon k) z := by
  have t : x.regular (canon k) := by
    cases x <;> simp only [Pick.regular,canon,mom] at * <;> exact r
  rw [Pick.agree (x.check h w k z r),Pick.agree (x.check h w (canon k) z t)]
  cases x <;> rfl

def canonicalOrders (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) (l : List Item) :=
  (l.map fun i => i.d.start w M B (canon (i.reroute k)) i.q).sum

lemma block (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) (l : Places)
    (ds : List Pick) (f : Slots ℂ)
    (r : ∀ z i j u v, (ds.map fun d => d.start w M B (mom i j u v) z).sum = f z i j u v) :
    canonicalOrders w M B k (Window.attach l ds) = tally l f k := by
  induction l with
  | nil => simp [canonicalOrders,Window.attach,tally]
  | cons p l ih =>
    unfold canonicalOrders tally at *
    simp only [Window.attach,bits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.map_map,List.sum_append,Function.comp_def,Item.reroute,
      canon,List.map_cons,List.sum_cons] at *
    rw [ih,r,r]

lemma block_add (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) (a b : List Item) :
    canonicalOrders w M B k (a++b) = canonicalOrders w M B k a + canonicalOrders w M B k b := by
  simp [canonicalOrders]

lemma readA (w : Cutoffs) (M : Model) (B : ℂ) (p q r s : Vec) :
    canonicalOrders w M B (mom p q r s) (Window.attach blocksA picksA) =
    foldA (startA w M B) p q r s := by
  rw [← countA]
  apply block
  intro z i j u v
  simp [picksA,chargedChoices,startA,
    Fintype.sum_prod_type,Fintype.sum_option]
  ac_rfl
lemma readB (w : Cutoffs) (M : Model) (B : ℂ) (p q r s : Vec) :
    canonicalOrders w M B (mom p q r s) (Window.attach blocksB picksB) =
    foldB (startB w M B) p q r s := by
  rw [← countB]
  apply block
  intro z i j u v
  simp [picksB,choicesB,chargedChoices,bits,startB,
    Fintype.sum_prod_type,Fintype.sum_option]
  ac_rfl
lemma readC (w : Cutoffs) (M : Model) (B : ℂ) (p q r s : Vec) :
    canonicalOrders w M B (mom p q r s) (Window.attach blocksC picksC) =
    foldC (startC w M B) p q r s := by
  rw [← countC]
  apply block
  intro z i j u v
  simp [picksC,choicesC,bits,startC,
    Fintype.sum_prod_type]
  ac_rfl
lemma readD (w : Cutoffs) (M : Model) (B : ℂ) (p q r s : Vec) :
    canonicalOrders w M B (mom p q r s) (Window.attach blocksD picksD) =
    foldD (startD w M B) p q r s := by
  rw [← countD]
  apply block
  intro z i j u v
  simp [picksD,bits,startD]
lemma readE (w : Cutoffs) (M : Model) (B : ℂ) (p q r s : Vec) :
    canonicalOrders w M B (mom p q r s) (Window.attach blocksE picksE) =
    foldE (startE w M B) p q r s := by
  rw [← countE]
  apply block
  intro z i j u v
  simp [picksE,bits,startE,
    Fintype.sum_prod_type]
  ac_rfl

theorem ledger_eq (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    orders ledger w M (f 0) (mom X.p X.q X.r X.s) = mixed w M (f 0) X.p X.q X.r X.s := by
  refine Eq.trans (b := canonicalOrders w M (f 0) (mom X.p X.q X.r X.s) ledger) ?_ ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact read_canon h w _ _ _ (permitted _ (routes X) i (configured i hi))
  simp only [ledger,block_add,readA,readB,readC,readD,readE,mixed,foldAll]
end MWZ.Link
