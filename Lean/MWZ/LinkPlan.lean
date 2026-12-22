module
public import MWZ.LinkClasses
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
/-- One orientation-independent representative for each undirected
path on the four labelled legs. The two possible charges are summed
separately. In C the two current vertices are ordered by label. -/
def blocksA : Places := [[0,1,2,3],[0,2,1,3],[0,3,1,2]]
def blocksB : Places := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,3,0,1],[2,3,1,0]]
def blocksC : Places := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,3,0],[1,3,2,0],[2,0,3,1],[2,1,3,0]]
def blocksD : Places := [[0,1,2,3],[0,1,3,2],[0,2,3,1],[1,2,3,0]]
def blocksE : Places := [[0,1,2,3],[0,2,1,3],[0,3,1,2],[1,2,0,3],[1,3,0,2],[2,3,0,1]]
set_option maxHeartbeats 4000000 in
theorem enumerate :
    blocksA.Nodup ∧ blocksA.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 1 1) && decide (r.getD 2 2 < r.getD 3 3) && decide (r.getD 0 0 < r.getD 2 2)) ∧
    blocksB.Nodup ∧ blocksB.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 1 1)) ∧
    blocksC.Nodup ∧ blocksC.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 2 2)) ∧
    blocksD.Nodup ∧ blocksD.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 1 1) && decide (r.getD 1 1 < r.getD 2 2)) ∧
    blocksE.Nodup ∧ blocksE.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 1 1) && decide (r.getD 2 2 < r.getD 3 3)) := by
  decide +kernel

def picksA := chargedChoices.flatMap fun x => chargedChoices.map fun y => Pick.a x y
def picksB := choicesB
def picksC := choicesC false
def picksD := bits.map Pick.d
def picksE := bits.flatMap fun s => bits.flatMap fun x => bits.map fun y => Pick.e s x y
def ledger : List Item :=
  attach blocksA picksA ++
  attach blocksB picksB ++
  attach blocksC picksC ++
  attach blocksD picksD ++
  attach blocksE picksE

set_option maxHeartbeats 9000000 in
theorem inventory :
    (attach blocksA picksA).length = 54 ∧
    (attach blocksB picksB).length = 144 ∧
    (attach blocksC picksC).length = 96 ∧
    (attach blocksD picksD).length = 16 ∧
    (attach blocksE picksE).length = 96 ∧
    ledger.length = 406 ∧ ledger.Nodup := by
  decide +kernel

abbrev Slots (α : Type) := Bool → Vec → Vec → Vec → Vec → α
def tally {α : Type} [AddCommMonoid α] (l : Places) (f : Slots α) (k : Mom) :=
  (l.map fun r =>
    f true (k (r.getD 0 0)) (k (r.getD 1 1)) (k (r.getD 2 2)) (k (r.getD 3 3)) +
    f false (k (r.getD 0 0)) (k (r.getD 1 1)) (k (r.getD 2 2)) (k (r.getD 3 3))).sum

def foldA {α : Type} [Add α] (f : Slots α) (p q r s : Vec) :=
  (f true p q r s + f false p q r s) +
  (f true p r q s + f false p r q s) +
  (f true p s q r + f false p s q r)
lemma countA {α : Type} [AddCommMonoid α] (f : Slots α) (p q r s : Vec) :
    tally blocksA f (mom p q r s) = foldA f p q r s := by
  simp only [tally,blocksA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,foldA,add_assoc]
  rfl

def foldB {α : Type} [Add α] (f : Slots α) (p q r s : Vec) :=
  (f true p q r s + f false p q r s) +
  (f true p q s r + f false p q s r) +
  (f true p r q s + f false p r q s) +
  (f true p r s q + f false p r s q) +
  (f true p s q r + f false p s q r) +
  (f true p s r q + f false p s r q) +
  (f true q r p s + f false q r p s) +
  (f true q r s p + f false q r s p) +
  (f true q s p r + f false q s p r) +
  (f true q s r p + f false q s r p) +
  (f true r s p q + f false r s p q) +
  (f true r s q p + f false r s q p)
lemma countB {α : Type} [AddCommMonoid α] (f : Slots α) (p q r s : Vec) :
    tally blocksB f (mom p q r s) = foldB f p q r s := by
  simp only [tally,blocksB,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,foldB,add_assoc]
  rfl

def foldC {α : Type} [Add α] (f : Slots α) (p q r s : Vec) :=
  (f true p q r s + f false p q r s) +
  (f true p q s r + f false p q s r) +
  (f true p r q s + f false p r q s) +
  (f true p r s q + f false p r s q) +
  (f true p s q r + f false p s q r) +
  (f true p s r q + f false p s r q) +
  (f true q p r s + f false q p r s) +
  (f true q p s r + f false q p s r) +
  (f true q r s p + f false q r s p) +
  (f true q s r p + f false q s r p) +
  (f true r p s q + f false r p s q) +
  (f true r q s p + f false r q s p)
lemma countC {α : Type} [AddCommMonoid α] (f : Slots α) (p q r s : Vec) :
    tally blocksC f (mom p q r s) = foldC f p q r s := by
  simp only [tally,blocksC,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,foldC,add_assoc]
  rfl

def foldD {α : Type} [Add α] (f : Slots α) (p q r s : Vec) :=
  (f true p q r s + f false p q r s) +
  (f true p q s r + f false p q s r) +
  (f true p r s q + f false p r s q) +
  (f true q r s p + f false q r s p)
lemma countD {α : Type} [AddCommMonoid α] (f : Slots α) (p q r s : Vec) :
    tally blocksD f (mom p q r s) = foldD f p q r s := by
  simp only [tally,blocksD,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,foldD,add_assoc]
  rfl

def foldE {α : Type} [Add α] (f : Slots α) (p q r s : Vec) :=
  (f true p q r s + f false p q r s) +
  (f true p r q s + f false p r q s) +
  (f true p s q r + f false p s q r) +
  (f true q r p s + f false q r p s) +
  (f true q s p r + f false q s p r) +
  (f true r s p q + f false r s p q)
lemma countE {α : Type} [AddCommMonoid α] (f : Slots α) (p q r s : Vec) :
    tally blocksE f (mom p q r s) = foldE f p q r s := by
  simp only [tally,blocksE,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,foldE,add_assoc]
  rfl

def foldAll {α : Type} [Add α] (fa fb fc fd fe : Slots α) (p q r s : Vec) :=
  foldA fa p q r s +
  foldB fb p q r s +
  foldC fc p q r s +
  foldD fd p q r s +
  foldE fe p q r s
def mixed (w : Cutoffs) (M : Model) (B : ℂ) :=
  foldAll (startA w M B) (startB w M B) (startC w M B) (startD w M B) (startE w M B)
def mixedV (w : Cutoffs) (M : Model) (S : Setup) :=
  foldAll (outA w M S) (outB w M S) (outC w M S) (outD w M S) (outE w M S)
end MWZ.Link

