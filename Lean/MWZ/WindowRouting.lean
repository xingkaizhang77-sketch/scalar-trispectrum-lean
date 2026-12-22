module
public import MWZ.WindowDiagrams
public import MWZ.Classification

/-! Match the labels to the Taylor monomials, the differentiated external
slots to their vertices, and every internal momentum to a one-edge cut. -/
open Clock QFT.Wick
@[expose] public noncomputable section
namespace MWZ.Window

variable {n : ℕ}

def Source.prime : Source → Bool
  | .charged _ d _ _ => timeFlag d
  | .mixing _ r => r
  | .current => true
  | .contact _ => false
  | .neutral space _ _ => !space

/-- 5 is the charge of the first charged vertex. Reversing q reverses
the physical charge of both 5 and 6 without changing Wick compatibility. -/
def Source.word (q : Bool) (i : ℕ) : Source → List ℕ
  | .charged a _ _ _ => [i,i,if q = a then 5 else 6]
  | .mixing a _ => [i,if q = a then 5 else 6]
  | .current => [i,6,5]
  | .contact a => [i,i,i,if q = a then 5 else 6]
  | .neutral _ _ _ => [i,i,6,5]

def passes (side : Fin n → Bool) : Bond n → Bool
  | .link _ a b => side a != side b
  | .leg .. => false

def cutSum (side : Fin n → Bool) (k : Mom) (G : List (Bond n)) : Vec :=
  (G.map fun e => match e with
    | .leg i v => if side v then k i else 0
    | .link .. => 0).sum

def useGraph (both : Bool) (G : List (Bond n)) :=
  both || !(G.any fun e => match e with | .link 3 _ _ => true | _ => false)

def wired (s : Spec n) (L : Layout n) (side : ℕ → Fin n → Bool) (G : List (Bond n)) :
    Bond n → Prop
  | .leg i v => L.ext[i]? = some ((L.words v).headD 0) ∧ s.dot i = (s.V v).prime
  | .link r i j => G.filter (passes (side r)) = [.link r i j] ∧
      s.internal r = some (cutSum (side r) s.k G)

structure Matched (q both : Bool) (L : Layout n) (s : Spec n)
    (side : ℕ → Fin n → Bool) : Prop where
  words : ∀ i, (L.words i).Perm ((s.V i).word q ((L.words i).headD 0))
  wires : ∀ G ∈ L.target, useGraph both G → ∀ e ∈ G, wired s L side G e

/-- A cut can equivalently be evaluated on the opposite side when
the external momenta sum to zero. -/
lemma cut_flip (G : List (Bond n)) (side : Fin n → Bool) (k : Mom)
    (h : cutSum (fun _ => true) k G = 0) :
    cutSum (fun i => !side i) k G = -cutSum side k G := by
  have eq : cutSum (fun i => !side i) k G + cutSum side k G = cutSum (fun _ => true) k G := by
    clear h
    unfold cutSum
    induction G with
    | nil => simp
    | cons e gs ih =>
      simp only [List.map_cons,List.sum_cons,add_add_add_comm]
      rw [ih]
      cases e with
      | leg i v => cases hs : side v <;> simp [hs]
      | link => simp
  exact eq_neg_of_add_eq_zero_left (eq.trans h)

def cutA (_ : ℕ) : Fin 2 → Bool := ![true,false]
def cutD (_ : ℕ) : Fin 2 → Bool := ![false,true]
def cutB (r : ℕ) : Fin 3 → Bool := if r = 0 then ![true,false,false] else ![false,false,true]
def cutE (r : ℕ) : Fin 3 → Bool := if r = 1 then ![false,true,false] else ![false,false,true]
def cutC : ℕ → Fin 4 → Bool
  | 0 => ![true,false,true,false]
  | 1 => ![false,false,true,false]
  | 2 => ![false,false,false,true]
  | _ => ![true,false,false,true]

theorem same_rule : wickRule = Higher.rule := rfl

theorem matchA (k : Mom) (q : Bool) (x y : Option Bool) :
    Matched q true A (specA k q x y) cutA := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [A,specA,Source.word]
  · simp [A,specA,cutA,wired,useGraph,Source.prime,passes,cutSum]

theorem matchB (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) :
    Matched q true B (specB k q x y) cutB := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [B,specB,Source.word]
  · simp [B,specB,cutB,wired,useGraph,Source.prime,passes,cutSum]

theorem matchC (k : Mom) (q : Bool) (x y both : Bool) :
    Matched q both C (specC k q x y both) cutC := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [C,specC,Source.word]
  · cases both <;> simp [C,specC,cutC,wired,useGraph,Source.prime,passes,cutSum]

theorem matchD (k : Mom) (q : Bool) (y : Bool) :
    Matched q true D (specD k q y) cutD := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [D,specD,Source.word]
  · simp [D,specD,cutD,wired,useGraph,Source.prime,passes,cutSum]

theorem matchE (k : Mom) (q : Bool) (s x y : Bool) :
    Matched q true E (specE k q s x y) cutE := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [E,specE,Source.word]
  · simp [E,specE,cutE,wired,useGraph,Source.prime,passes,cutSum]

theorem matchT (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) :
    Matched q true T (specT k q x y) cutD := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [T,specT,Source.word]
  · simp [T,specT,cutD,wired,useGraph,Source.prime,passes,cutSum]

theorem matchU (k : Mom) (q : Bool) (x y : Bool) :
    Matched q true U (specU k q x y) cutE := by
  constructor
  · intro i; fin_cases i <;> cases q <;> simp [U,specU,Source.word]
  · simp [U,specU,cutE,wired,useGraph,Source.prime,passes,cutSum]

end MWZ.Window
