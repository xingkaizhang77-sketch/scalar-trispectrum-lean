module
public import MWZ.SelectionAllCuts

/-! Statement used in the finite signal theorem. The reference lists
appear only on the right of the comparison, never in the cut predicate. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window MWZ.Link
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem valid (i : Item) : (i.job 0).L.Valid := by
  rcases i with ⟨p,q,d⟩
  cases d with
  | a => exact validA
  | b => exact validB
  | c => exact validC
  | d => exact validD
  | e => exact validE
  | t => exact validT
  | u => exact validU

def Raw (I : Labels) (S : List Item) :=
  ∀ i ∈ S, ∀ u, i ∈ selected I S ↔
    fromWick I (i.job 0).L (i.job 0).side (i.job 0).both i.place u

theorem generated (I : Labels) (S : List Item) : Raw I S := by
  intro i m u
  rw [selected,List.mem_filter,and_iff_right m,test_at I i 0]
  exact agrees (valid i) .. 

theorem no_contact (I p : Labels) (s : Sides 1) (u : Equiv.Perm (Fin 1)) :
    ¬ fromWick I Link.quartic s true p u := by
  rw [← agrees valid4]
  simp [keep,Link.quartic,hits]

theorem cubic_contact :
    (⟨[1,1,1],![[1,1,1]],List.replicate 6 [.leg 0 0,.leg 1 0,.leg 2 0]⟩ : Layout 1).Valid := by
  unfold Layout.Valid; decide +kernel

def cubic : Layout 1 :=
  ⟨[1,1,1],![[1,1,1]],List.replicate 6 [.leg 0 0,.leg 1 0,.leg 2 0]⟩

theorem no_cubic (I p : Labels) (s : Sides 1) (u : Equiv.Perm (Fin 1)) :
    ¬ fromWick I cubic s true p u := by
  have h : cubic.Valid := cubic_contact
  rw [← agrees h]
  simp [keep,cubic,hits]

/-- Full insertion and charge choices, the two C paths under their
exchange of mixing slots, and all external permutations. -/
def Orbits : Prop :=
  (Complete blocksA labelsA ∧ Complete blocksB labelsB ∧ Complete fullC labelsC ∧
    Complete blocksD labelsD ∧ Complete blocksE permPair) ∧
  Complete blocksC orbitSplitC ∧
  ((triT.flatMap orbitT).Perm (List.range 3).permutations' ∧
    (triT.flatMap orbitT).Nodup ∧
    (triU.flatMap orbitU).Perm (List.range 3).permutations' ∧
    (triU.flatMap orbitU).Nodup) ∧
  ((∀ x : Bool, x ∈ bits) ∧ (∀ x : Option Bool, x ∈ chargedChoices) ∧
    bits.Nodup ∧ chargedChoices.Nodup) ∧
  (Stable pair A cutA true blocksA labelsA ∧ Stable pair B cutB true blocksB labelsB ∧
    Stable pair C cutC false blocksC orbitSplitC ∧ Stable pair D cutD true blocksD labelsD ∧
    Stable pair E cutE true blocksE permPair) ∧
  (Stable fourth A cutA true blocksA labelsA ∧ Stable fourth B cutB true blocksB labelsB ∧
    Stable fourth C cutC true fullC labelsC ∧ Stable fourth D cutD true blocksD labelsD ∧
    Stable fourth E cutE true blocksE permPair) ∧
  (Stable third T cutD true triT orbitT ∧ Stable third U cutE true triU orbitU) ∧
  ((attach fullC (choicesC true)).flatMap expandC).Perm (attach blocksC (choicesC false)) ∧
  (∀ p ∈ (List.range 4).permutations',
      C.target.map (hits pair p cutC) =
        [keep pair C cutC false p,keep pair C cutC false (exchange p)] ∧
      C.target.map (hits fourth p cutC) =
        [keep fourth C cutC false p,keep fourth C cutC false (exchange p)]) ∧
  (∀ p k q x y a t, rhsT p (k ∘ Equiv.swap 0 1) q x y a t = rhsT p k q x y a t) ∧
  (∀ p k q x y a t, rhsU p (k ∘ Equiv.swap 1 2) (!q) y x (a ∘ swapU) (t ∘ swapU) =
    rhsU p k q x y a t)

theorem orbits : Orbits :=
  ⟨all_labels,all_split,all_three,choices,pair_stable,fourth_stable,third_stable,
   bothC_paths.1,bothC_paths.2,symmetricT,symmetricU⟩

structure Coverage (n : ℕ) (I : Labels) (S ref : List Item) : Prop where
  wick : Raw I S
  allRows : Exact n I S
  allCuts : Intrinsic I S
  softLine : Path n I S
  unique : S.Nodup
  comparison : selected I S = ref

structure Proven : Prop where
  classes : Families
  relabel : Orbits
  noFour : ∀ I p s u, ¬ fromWick I Link.quartic s true p u
  noThree : ∀ I p s u, ¬ fromWick I cubic s true p u
  double : FourChecks pair false blocksC
  single : FourChecks fourth true fullC
  squeezed : Certified third T cutD true triT ∧ Certified third U cutE true triU
  ab : Coverage 4 pair ledger Window.collapsed
  bc : Coverage 4 fourth Link.full Window.single
  tu : Coverage 3 third threeLedger Window.squeezed
  fourthPath : ExternalPath 4 Link.full
  thirdPath : ExternalPath 3 threeLedger
  counts : (selected pair ledger).length = 98 ∧ (selected fourth Link.full).length = 112 ∧
    (selected third threeLedger).length = 28

theorem prove : Proven := by
  have a := pair_rows.1.trans pair_eq
  have b := fourth_rows.1.trans fourth_eq
  have c := third_rows.1.trans third_eq
  refine ⟨families,orbits,no_contact,no_cubic,pair_checks,fourth_checks,third_checks,
    ⟨generated _ _,exact_rows pair_consistent,intrinsic (exact_rows pair_consistent),
      along pair_consistent,inventory.2.2.2.2.2.2,a⟩,
    ⟨generated _ _,exact_rows fourth_consistent,intrinsic (exact_rows fourth_consistent),
      along fourth_consistent,inventory_full.2.1,b⟩,
    ⟨generated _ _,exact_rows third_consistent,intrinsic (exact_rows third_consistent),
      along third_consistent,third_rows.2.1,c⟩,
    external_path (external fourth_consistent rigid4),external_path (external third_consistent rigid3),?_⟩
  rw [a,b,c]
  exact sizes

variable {M : Model} {g : Action.Grad} {pot f v : Wave}

/-- Equality of Dyson sums from the inferred list with the reference
SK integrals and, separately, the branchwise verification of every row. -/
def Readout (S ref : List Item) (w : Cutoffs) (M : Model) (z : ℂ) (k : Mom) :=
  Regular S k → Result S w M z k ∧ orders S w M z k = integrals ref w M k

theorem compare {n : ℕ} {I : Labels} {S ref : List Item} {w : Cutoffs} {z : ℂ} {k : Mom}
    (v : Coverage n I S ref) (u : Regular ref k → Result ref w M z k) :
    Readout (selected I S) ref w M z k := by
  rw [v.comparison]
  exact fun h => ⟨u h,(u h).2⟩

theorem partition (I : Labels) (S : List Item) (w : Cutoffs) (M : Model) (z : ℂ) (k : Mom) :
    orders S w M z k = orders (selected I S) w M z k + orders (rest I S) w M z k := by
  rw [← orderPlus]
  exact ((List.filter_append_perm (test I) S).symm.map
    (fun i => i.d.start w M z (i.reroute k) i.q)).sum_eq

def Split (M : Model) (z : ℂ) :=
  (∀ (w : Cutoffs) (X : MWZ.Late.Legs),
    Channel w M z X (selected pair ledger) (rest pair ledger) ∧
    Channel w M z X (selected fourth Link.full) (rest fourth Link.full)) ∧
    ∀ w k, orders threeLedger w M z k =
      orders (selected third threeLedger) w M z k + orders (rest third threeLedger) w M z k

theorem channels (h : EOM M g pot f v) : Split M (f 0) := by
  refine ⟨fun w X => ?_,fun w k => partition ..⟩
  obtain ⟨a,b,c,d,_,_⟩ := goodLists
  refine ⟨channel h w X _ _ ?_ ?_ ((two_ledgers h w X).trans (partition ..)),
    channel h w X _ _ ?_ ?_ (partition ..)⟩
  · rwa [prove.ab.comparison]
  · rwa [pair_rows.2]
  · rwa [prove.bc.comparison]
  · rwa [fourth_rows.2]

end MWZ.Selection
