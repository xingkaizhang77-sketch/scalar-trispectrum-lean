module
public import MWZ.SelectionOrbit

/-! Filter *every summand* of the unselected order. The criterion only
inspects the incidence data and label assignment. No wave function,
regularity or asymptotic test is needed to perform the selection. -/
open Clock Clock.Bulk Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window MWZ.Link
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000

/-- Zero is a dummy argument to project the momentum-independent layout
of an Item. The next lemma identifies the result for any actual momenta. -/
def test (I : Labels) (i : Item) : Bool :=
  let j := i.job 0
  keep I j.L j.side j.both i.place

theorem test_at (I : Labels) (i : Item) (k : Mom) :
    test I i = keep I (i.job k).L (i.job k).side (i.job k).both i.place := by
  rcases i with ⟨p,q,d⟩; cases d <;> rfl

def selected (I : Labels) (S : List Item) := S.filter (test I)
def rest (I : Labels) (S : List Item) := S.filter (fun i => !(test I i))

theorem pair_rows :
    selected pair ledger = pairTrees ∧ rest pair ledger = otherCollapsed := by decide +kernel
theorem fourth_rows :
    selected fourth Link.full = fourthTrees ∧ rest fourth Link.full = otherSingle := by decide +kernel
theorem third_rows :
    selected third threeLedger = thirdTrees ∧ threeLedger.Nodup ∧
    threeLedger.length = 60 ∧ (rest third threeLedger).length = 32 := by decide +kernel

def consistent (n : ℕ) (I : Labels) (i : Item) (k : Mom) :=
  let j := i.job k
  ∀ G ∈ j.L.target, useGraph j.both G = true →
    hits I i.place j.side G = test I i ∧
    (labels i.place (fun _ => true) G).Perm (List.range n)

instance (n : ℕ) (I : Labels) (i : Item) (k : Mom) : Decidable (consistent n I i k) := by
  unfold consistent; dsimp; infer_instance

theorem pair_consistent : ∀ i ∈ ledger, consistent 4 pair i 0 := by decide +kernel
theorem fourth_consistent : ∀ i ∈ Link.full, consistent 4 fourth i 0 := by decide +kernel
theorem third_consistent : ∀ i ∈ threeLedger, consistent 3 third i 0 := by decide +kernel

lemma at_k (n : ℕ) (I : Labels) (i : Item) (k : Mom) :
    consistent n I i 0 → consistent n I i k := by
  rcases i with ⟨p,q,d⟩; cases d <;> exact id

lemma matched (i : Item) (k : Mom) :
    Matched i.q (i.job k).both (i.job k).L (i.job k).s (i.job k).side := by
  rcases i with ⟨p,q,d⟩
  cases d with
  | a x y => exact matchA _ _ _ _
  | b x y => exact matchB _ _ _ _
  | c x y b => exact matchC _ _ _ _ _
  | d y => exact matchD _ _ _
  | e z x y => exact matchE _ _ _ _ _
  | t x y => exact matchT _ _ _ _
  | u x y => exact matchU _ _ _ _

theorem assigned (i : Item) (k : Mom) : (i.job k).s.k = assign i.place k := by
  rcases i with ⟨p,q,d⟩; cases d <;> rfl

/-- The iff applies separately to every represented Wick path. A failed
test means there is no such labelled line, even if the size of some
unrelated diagonal also tends to zero. -/
def Exact (n : ℕ) (I : Labels) (S : List Item) :=
  ∀ i ∈ S, ∀ k : Mom, ∀ G ∈ (i.job k).L.target, useGraph (i.job k).both G = true →
    (i ∈ selected I S ↔ ∃ r a b, Bond.link r a b ∈ G ∧ touches I i.place ((i.job k).side r) G) ∧
    (vector (List.range n) k = 0 → i ∈ selected I S →
      ∃ r a b, G.filter (passes ((i.job k).side r)) = [.link r a b] ∧
        carries (i.job k).s r (vector I k))

theorem exact_rows {n : ℕ} {I : Labels} {S : List Item}
    (v : ∀ i ∈ S, consistent n I i 0) : Exact n I S := by
  intro i m k G g u
  obtain ⟨h,t⟩ := at_k n I i k (v i m) G g u
  have e : i ∈ selected I S ↔ hits I i.place (i.job k).side G = true := by
    rw [selected,List.mem_filter,h,and_iff_right m]
  refine ⟨e.trans (hits_iff ..),fun hk hs => momentum (matched i k) (assigned i k) g u ?_ (e.mp hs)⟩
  rw [assigned,labels_momentum]
  exact (t.map k).sum_eq.trans hk

end MWZ.Selection
