module
public import MWZ.SelectionCut
/-!
Scan the complete sets of label representatives. Work on single-path
representatives of C for the pair cut. For the external cut both Wick
paths of a C representative are tested, with their original multiplicity.
The definition of each scan is independent of the three paper lists.
-/
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window MWZ.Link
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

def pair : Labels := [0,1]
def fourth : Labels := [3]
def third : Labels := [2]

/-- Canonical external placements for the two three-point layouts.
T has a symmetric pair. In U the two mixing slots are exchangeable
when the charge is reversed and their derivative flags interchanged. -/
def triT : Places := [[0,1,2],[0,2,1],[1,2,0]]
def triU : Places := [[0,1,2],[1,0,2],[2,0,1]]
def orbitT (p : Labels) := [p,[p.getD 1 1,p.getD 0 0,p.getD 2 2]]
def orbitU (p : Labels) := [p,[p.getD 0 0,p.getD 2 2,p.getD 1 1]]

theorem all_three :
    (triT.flatMap orbitT).Perm (List.range 3).permutations' ∧
    (triT.flatMap orbitT).Nodup ∧
    (triU.flatMap orbitU).Perm (List.range 3).permutations' ∧
    (triU.flatMap orbitU).Nodup := by decide +kernel

/-- In the split ledger choose the lower current label first.
Exchanging the two ends exchanges the mixing slots as well. -/
def orbitSplitC (p : Labels) :=
  [p,[p.getD 2 2,p.getD 3 3,p.getD 0 0,p.getD 1 1]]
theorem all_split : Complete blocksC orbitSplitC := by unfold Complete; decide +kernel

def picksT := chargedChoices.flatMap fun x => bits.map fun y => Pick.t x y
def picksU := bits.flatMap fun x => bits.map fun y => Pick.u x y
def threeLedger := attach triT picksT ++ attach triU picksU

variable {n : ℕ}

def keep (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (p : Labels) :=
  L.target.any fun G => useGraph both G && hits I p s G

def scan (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (ps : Places) :=
  ps.filter (keep I L s both)

def fromWick (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (p : Labels)
    (u : Equiv.Perm (Fin n)) :=
  true ∈ (wick L u).map (predicate I p s both)

theorem agrees {L : Layout n} (v : L.Valid)
    (I : Labels) (s : Sides n) (both : Bool) (p : Labels) (u : Equiv.Perm (Fin n)) :
    keep I L s both p = true ↔ fromWick I L s both p u := by
  rw [fromWick,wick_cut v,Multiset.mem_coe,keep,List.any_eq_true,List.mem_map]

/-- Each retained contraction has the same cut verdict as the whole
representative. Thus scanning by representative loses no paths and no
multiplicity. In particular it cannot keep just one of two opposite votes. -/
def UniformCuts (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (ps : Places) : Prop :=
  ∀ p ∈ ps, ∀ G ∈ L.target, useGraph both G = true → hits I p s G = keep I L s both p

instance (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (ps : Places) :
    Decidable (UniformCuts I L s both ps) := by unfold UniformCuts; infer_instance

theorem criterion_iff {I : Labels} {L : Layout n} {s : Sides n} {both : Bool} {ps : Places}
    (v : UniformCuts I L s both ps) {p : Labels} (m : p ∈ ps)
    {G : List (Bond n)} (g : G ∈ L.target) (u : useGraph both G = true) :
    p ∈ scan I L s both ps ↔ ∃ r i j, Bond.link r i j ∈ G ∧ touches I p (s r) G := by
  rw [scan,List.mem_filter,and_iff_right m,← v p m G g u,hits_iff]

structure Certified (I : Labels) (L : Layout n) (s : Sides n) (both : Bool) (ps : Places) :
    Prop where
  contractions : L.Valid
  uniform : UniformCuts I L s both ps
  criterion : ∀ p ∈ ps, ∀ G ∈ L.target, useGraph both G = true →
    (p ∈ scan I L s both ps ↔ ∃ r i j, Bond.link r i j ∈ G ∧ touches I p (s r) G)
  derived : ∀ p u, keep I L s both p = true ↔ fromWick I L s both p u

theorem certify {I : Labels} {L : Layout n} {s : Sides n} {both : Bool} {ps : Places}
    (h : L.Valid) (v : UniformCuts I L s both ps) : Certified I L s both ps :=
  ⟨h,v,fun _ m _ g u => criterion_iff v m g u,agrees h I s both⟩

def FourChecks (I : Labels) (both : Bool) (ps : Places) :=
  Certified I A cutA true blocksA ∧ Certified I B cutB true blocksB ∧
  Certified I C cutC both ps ∧ Certified I D cutD true blocksD ∧
  Certified I E cutE true blocksE

theorem pair_checks : FourChecks pair false blocksC :=
  ⟨certify validA (by decide +kernel),certify validB (by decide +kernel),
   certify validC (by decide +kernel),certify validD (by decide +kernel),
   certify validE (by decide +kernel)⟩

theorem fourth_checks : FourChecks fourth true fullC :=
  ⟨certify validA (by decide +kernel),certify validB (by decide +kernel),
   certify validC (by decide +kernel),certify validD (by decide +kernel),
   certify validE (by decide +kernel)⟩

theorem third_checks : Certified third T cutD true triT ∧ Certified third U cutE true triU :=
  ⟨certify validT (by decide +kernel),certify validU (by decide +kernel)⟩

def four (I : Labels) (both : Bool) (ps : Places) :=
  attach (scan I A cutA true blocksA) picksA ++
  attach (scan I B cutB true blocksB) picksB ++
  attach (scan I C cutC both ps) (choicesC both) ++
  attach (scan I D cutD true blocksD) picksD ++
  attach (scan I E cutE true blocksE) picksE

def three (I : Labels) :=
  attach (scan I T cutD true triT) picksT ++
  attach (scan I U cutE true triU) picksU

def pairTrees := four pair false blocksC
def fourthTrees := four fourth true fullC
def thirdTrees := three third

theorem selected_pair :
    scan pair A cutA true blocksA = plain ∧
    scan pair B cutB true blocksB = pairB ∧
    scan pair C cutC false blocksC = pairC ∧
    scan pair D cutD true blocksD = [] ∧
    scan pair E cutE true blocksE = [] := by decide +kernel

theorem selected_fourth :
    scan fourth A cutA true blocksA = [] ∧
    scan fourth B cutB true blocksB = singleBE ∧
    scan fourth C cutC true fullC = singleC ∧
    scan fourth D cutD true blocksD = plain ∧
    scan fourth E cutE true blocksE = singleBE := by decide +kernel

theorem selected_third :
    scan third T cutD true triT = [[0,1,2]] ∧
    scan third U cutE true triU = singleU := by decide +kernel

theorem pair_eq : pairTrees = Window.collapsed := by
  obtain ⟨a,b,c,d,e⟩ := selected_pair
  rw [pairTrees,four,a,b,c,d,e]
  rfl

theorem fourth_eq : fourthTrees = Window.single := by
  obtain ⟨a,b,c,d,e⟩ := selected_fourth
  rw [fourthTrees,four,a,b,c,d,e]
  rfl

theorem third_eq : thirdTrees = Window.squeezed := by
  obtain ⟨a,b⟩ := selected_third
  rw [thirdTrees,three,a,b]
  rfl

end MWZ.Selection
