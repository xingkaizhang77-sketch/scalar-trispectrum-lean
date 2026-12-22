module
public import MWZ.Trees
public import Mathlib.Data.Fintype.Perm

/-! Wick certificates for all orders of insertion, with the external labels
fixed. The two paths through the four-site chain have different cut momenta. -/
open QFT.Wick QFT.InIn
@[expose] public section
namespace MWZ.Window

variable {n : ℕ}

inductive Bond (n : ℕ) where
  | leg (i : ℕ) (v : Fin n)
  | link (r : ℕ) (i j : Fin n)
  deriving DecidableEq, Repr

open Bond

structure Layout (n : ℕ) where
  ext : List ℕ
  words : Fin n → List ℕ
  target : List (List (Bond n))

/-- Same charged contractions as Higher.rule. Positive/negative labels 5/6
are dummy names for conjugate fields, relative to the chosen orientation. -/
def wickRule : PairingRule ℕ where
  allowSelf := false
  contracts i j := if i < 5 then i == j else (i == 5 && j == 6) || (i == 6 && j == 5)

/-- Read the label of the external group attached to the current site. -/
def group (G : Graph ℕ n) (i : Fin n) :=
  (G.findSome? fun e => match e with
    | .boundary _ j f _ => if i = j then some f else none
    | _ => none).getD 0

def crossed (G : Graph ℕ n) : Bool :=
  G.any fun e => match e with
  | .bulk i j _ _ =>
    (group G i == 1 && group G j == 4) || (group G i == 4 && group G j == 1)
  | _ => false

/-- Labels 0,1,2,3 stand for the central cut, first mixing, second
mixing and crossed central cut. Three-site stars have no central edge. -/
def channel (G : Graph ℕ n) (i j : Fin n) : ℕ :=
  if n = 2 then 0 else
  let a := group G i
  let b := group G j
  if a = 4 ∨ b = 4 then 2 else
  if a = 2 ∨ b = 2 then 1 else
  if n = 4 ∧ crossed G then 3 else 0

def relabel (u : Fin n → Fin n) (G : Graph ℕ n) : Edge ℕ n → Bond n
  | .boundary i v _ _ => leg i (u v)
  | .bulk i j _ _ => if u i ≤ u j then link (channel G i j) (u i) (u j)
                     else link (channel G i j) (u j) (u i)

def record (u : Fin n → Fin n) (G : Graph ℕ n) : Multiset (Bond n) :=
  ↑(G.map (relabel u G))

def contractions (L : Layout n) (u : Fin n → Fin n) :=
  let w := word L.ext (L.words ∘ u)
  (wickRule.select 0 w).map (graph w)

def Layout.expected (L : Layout n) : Multiset (Multiset (Bond n)) :=
  ↑(L.target.map (fun g : List (Bond n) => (g : Multiset (Bond n))))

def Layout.Valid (L : Layout n) : Prop :=
  ∀ u : Fin n → Fin n,
    (↑((contractions L u).map (record u)) : Multiset (Multiset (Bond n))) =
      if ∀ i j, u i = u j → i = j then L.expected else 0

def A : Layout 2 :=
  ⟨[1,1,3,3], ![[1,1,5],[3,3,6]], List.replicate 4
    [leg 0 0, leg 1 0, leg 2 1, leg 3 1, link 0 0 1]⟩
def D : Layout 2 :=
  ⟨[1,1,1,4], ![[1,1,1,5],[4,6]], List.replicate 6
    [leg 0 0, leg 1 0, leg 2 0, leg 3 1, link 0 0 1]⟩
def T : Layout 2 :=
  ⟨[1,1,4], ![[1,1,5],[4,6]], List.replicate 2
    [leg 0 0, leg 1 0, leg 2 1, link 0 0 1]⟩
def B : Layout 3 :=
  ⟨[1,1,3,4], ![[1,1,5],[3,6,5],[4,6]], List.replicate 2
    [leg 0 0, leg 1 0, leg 2 1, leg 3 2, link 0 0 1, link 2 1 2]⟩
def E : Layout 3 :=
  ⟨[1,1,2,4], ![[1,1,6,5],[2,5],[4,6]], List.replicate 2
    [leg 0 0, leg 1 0, leg 2 1, leg 3 2, link 1 0 1, link 2 0 2]⟩
def U : Layout 3 :=
  ⟨[1,2,4], ![[1,6,5],[2,5],[4,6]],
    [[leg 0 0, leg 1 1, leg 2 2, link 1 0 1, link 2 0 2]]⟩
def C : Layout 4 :=
  ⟨[1,2,3,4], ![[1,6,5],[3,6,5],[2,5],[4,6]],
   [[leg 0 0,leg 1 2,leg 2 1,leg 3 3,link 0 0 1,link 1 0 2,link 2 1 3],
    [leg 0 0,leg 1 2,leg 2 1,leg 3 3,link 3 0 1,link 2 0 3,link 1 1 2]]⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem validA : A.Valid := by unfold Layout.Valid; decide +kernel
theorem validD : D.Valid := by unfold Layout.Valid; decide +kernel
theorem validT : T.Valid := by unfold Layout.Valid; decide +kernel
theorem validB : B.Valid := by unfold Layout.Valid; decide +kernel
theorem validE : E.Valid := by unfold Layout.Valid; decide +kernel
theorem validU : U.Valid := by unfold Layout.Valid; decide +kernel
theorem validC : C.Valid := by unfold Layout.Valid; decide +kernel

end MWZ.Window
