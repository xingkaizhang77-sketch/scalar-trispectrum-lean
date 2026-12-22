module
public import MWZ.WindowPicks
public import MWZ.WindowTaylor

/-! Selected channel sums in §6.2. The choice of external channel and of
the soft attachment is explicit. No hierarchy is used to evaluate a line. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Window

abbrev Places := List (List ℕ)

def plain : Places := [[0,1,2,3]]
def pairB : Places := [[0,1,2,3],[0,1,3,2],[2,3,0,1],[2,3,1,0]]
def pairC : Places := [[0,1,2,3],[0,1,3,2],[1,0,2,3],[1,0,3,2]]
def singleBE : Places := [[0,1,2,3],[0,2,1,3],[1,2,0,3]]
def singleC : Places := [[0,1,2,3],[0,2,1,3],[1,0,2,3]]
def singleU : Places := [[0,1,2],[1,0,2]]

/-- In the second C contraction, the vertices carrying the two nonmixing
hard legs are exchanged relative to the fixed hard and soft mixings. -/
def routesC (p : List ℕ) := [p,[p.getD 2 2,p.getD 1 1,p.getD 0 0,p.getD 3 3]]

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

theorem placements :
    pairB.Perm ((List.range 4).permutations'.filter fun r =>
      r.getD 0 0 / 2 == r.getD 1 1 / 2 && decide (r.getD 0 0 < r.getD 1 1)) ∧
    pairC.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < 2) && decide (r.getD 1 1 < 2)) ∧
    singleBE.Perm ((List.range 4).permutations'.filter fun r =>
      r.getD 3 3 == 3 && decide (r.getD 0 0 < r.getD 1 1)) ∧
    (singleC.flatMap routesC).Perm ((List.range 3).permutations'.map (· ++ [3])) ∧
    singleU.Perm ((List.range 2).permutations'.map (· ++ [2])) := by
  decide +kernel

structure Item where
  place : List ℕ
  q : Bool
  d : Pick
  deriving DecidableEq

def bits : List Bool := [true,false]
def chargedChoices : List (Option Bool) := [none,some false,some true]

theorem choices :
    (∀ x : Bool, x ∈ bits) ∧ (∀ x : Option Bool, x ∈ chargedChoices) ∧
    bits.Nodup ∧ chargedChoices.Nodup := by decide +kernel

def attach (ps : Places) (ds : List Pick) : List Item :=
  ps.flatMap fun r => bits.flatMap fun q => ds.map fun d => ⟨r,q,d⟩

def choicesB := chargedChoices.flatMap fun x => bits.map fun y => Pick.b x y
def choicesC (both : Bool) := bits.flatMap fun x => bits.map fun y => Pick.c x y both

def collapsed : List Item :=
  attach plain (chargedChoices.flatMap fun x => chargedChoices.map fun y => .a x y) ++
  attach pairB choicesB ++ attach pairC (choicesC false)

def single : List Item :=
  attach singleBE choicesB ++ attach singleC (choicesC true) ++
  attach plain (bits.map .d) ++
  attach singleBE (bits.flatMap fun s => bits.flatMap fun x => bits.map fun y => .e s x y)

def squeezed : List Item :=
  attach [[0,1,2]] (chargedChoices.flatMap fun x => bits.map fun y => .t x y) ++
  attach singleU (bits.flatMap fun x => bits.map fun y => .u x y)

/-- These count summands before the SK sum, splitting spatial and temporal
gradient terms. In single C each summand contains two Wick paths. -/
theorem sizes : collapsed.length = 98 ∧ single.length = 112 ∧ squeezed.length = 28 := by
  decide +kernel

theorem distinct : collapsed.Nodup ∧ single.Nodup ∧ squeezed.Nodup := by decide +kernel

def Item.reroute (i : Item) (k : Mom) : Mom := fun r => k (i.place.getD r r)
def Item.job (i : Item) (k : Mom) := i.d.make (i.reroute k) i.q

def Regular (S : List Item) (k : Mom) :=
  ∀ i ∈ S, i.d.regular (i.reroute k)

def orders (S : List Item) (w : Cutoffs) (p : Model) (b : ℂ) (k : Mom) :=
  (S.map fun i => i.d.start w p b (i.reroute k) i.q).sum

def integrals (S : List Item) (w : Cutoffs) (p : Model) (k : Mom) :=
  (S.map fun i => i.d.finish w p (i.reroute k) i.q).sum

def Result (S : List Item) (w : Cutoffs) (p : Model) (b : ℂ) (k : Mom) :=
  (∀ i ∈ S, (i.job k).ok w p b i.q) ∧
    orders S w p b k = integrals S w p k

theorem assemble {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (S : List Item) (w : Cutoffs) (k : Mom) (hk : Regular S k) :
    Result S w p (f 0) k := by
  have hc : ∀ i ∈ S, (i.job k).ok w p (f 0) i.q :=
    fun i hi => i.d.check h w (i.reroute k) i.q (hk i hi)
  refine ⟨hc, congrArg List.sum ?_⟩
  apply List.map_congr_left
  intro i hi
  exact Pick.agree (hc i hi)

end MWZ.Window
