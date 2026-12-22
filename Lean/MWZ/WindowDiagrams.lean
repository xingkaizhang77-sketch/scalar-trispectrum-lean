module
public import MWZ.WindowMeasure

/-! Seven diagram classes, before any soft expansion or integration by
parts. External slots k 0, k 1, ... correspond to k₁, k₂, ... in the paper.
q chooses the charge of the first charged vertex. -/
open Clock Clock.Bulk Complex QFT.InIn
@[expose] public noncomputable section
namespace MWZ.Window
abbrev Mom := ℕ → Vec
def timeFlag (x : Option Bool) : Bool := x == some false
def ins (p : Model) (s : Source) (b : Bool) (η : ℝ) := I * sign b * factor p η s
def prop {n : ℕ} (p : Model) (k : Vec) (a : Signs n) (t : Times n) (i j : Fin n) :=
  Dline (BD.Schlafli.mode (mag k) p.m) a t i j

variable {p : Model} {g : Action.Grad} {pot f v : Wave}

lemma zero_edge {n : ℕ} (a : Signs n) (t : Times n) (i j : Fin n) :
    Dline (fun _ => 0) a t i j = 0 := by
  unfold Dline
  rw [heavy_eq]
  cases a i <;> cases a j <;> simp [propagator]

/-- (a) Direct exchange, with all four interaction combinations. -/
def specA (k : Mom) (q : Bool) (x y : Option Bool) : Spec 2 where
  V := ![.charged q x (k 0) (k 1), .charged (!q) y (k 2) (k 3)]
  k := k
  dot
    | 0 => timeFlag x
    | 1 => timeFlag x
    | 2 => timeFlag y
    | 3 => timeFlag y
    | _ => false
  internal
    | 0 => some (k 0 + k 1)
    | _ => none

def rhsA (p : Model) (k : Mom) (q : Bool) (x y : Option Bool) (a : Signs 2) (t : Times 2) :=
  4 * ins p (.charged q x (k 0) (k 1)) (a 0) (t 0) *
    ins p (.charged (!q) y (k 2) (k 3)) (a 1) (t 1) *
    external (k 0) (timeFlag x) (a 0) (t 0) *
    external (k 1) (timeFlag x) (a 0) (t 0) *
    external (k 2) (timeFlag y) (a 1) (t 1) *
    external (k 3) (timeFlag y) (a 1) (t 1) *
    prop p (k 0 + k 1) a t 0 1

theorem diagramA (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (x y : Option Bool)
    (pos : 0 < mag (k 0 + k 1)) :
    Checked w A (input p (f 0) (specA k q x y)) (rhsA p k q x y) := by
  apply verify h w validA
  · intro r k' he
    simp only [specA] at he
    split at he <;> simp_all
  · intro a t
    simp [reading, A, specA, rhsA, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

/-- (b) One mixing on leg 4. The internal AB line carries k₁+k₂. -/
def specB (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) : Spec 3 where
  V := ![.charged q x (k 0) (k 1), .current, .mixing (!q) y]
  k := k
  dot
    | 0 => timeFlag x
    | 1 => timeFlag x
    | 2 => true
    | 3 => y
    | _ => false
  internal
    | 0 => some (k 0 + k 1)
    | 2 => some (k 3)
    | _ => none

def rhsB (p : Model) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) (a : Signs 3) (t : Times 3) :=
  2 * ins p (.charged q x (k 0) (k 1)) (a 0) (t 0) *
    ins p (.current) (a 1) (t 1) *
    ins p (.mixing (!q) y) (a 2) (t 2) *
    external (k 0) (timeFlag x) (a 0) (t 0) *
    external (k 1) (timeFlag x) (a 0) (t 0) *
    external (k 2) true (a 1) (t 1) *
    external (k 3) y (a 2) (t 2) *
    prop p (k 0 + k 1) a t 0 1 * prop p (k 3) a t 1 2

theorem diagramB (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool)
    (pos : 0 < mag (k 0 + k 1) ∧ 0 < mag (k 3)) :
    Checked w B (input p (f 0) (specB k q x y)) (rhsB p k q x y) := by
  apply verify h w validB
  · intro r k' he
    simp only [specB] at he
    rcases pos with ⟨h1,h2⟩
    split at he <;> simp_all
  · intro a t
    simp [reading, B, specB, rhsB, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

/-- (c) Two mixings. With both=true the alternate pairing is included.
With both=false the labelled 12|34 channel excludes the 14|23 pairing. -/
def specC (k : Mom) (q : Bool) (x y both : Bool) : Spec 4 where
  V := ![.current, .current, .mixing q x, .mixing (!q) y]
  k := k
  dot
    | 0 => true
    | 1 => x
    | 2 => true
    | 3 => y
    | _ => false
  internal
    | 0 => some (k 0 + k 1)
    | 1 => some (k 1)
    | 2 => some (k 3)
    | 3 => if both then some (k 0 + k 3) else none
    | _ => none

def rhsC (p : Model) (k : Mom) (q : Bool) (x y both : Bool) (a : Signs 4) (t : Times 4) :=
  ins p (.current) (a 0) (t 0) *
    ins p (.current) (a 1) (t 1) *
    ins p (.mixing q x) (a 2) (t 2) *
    ins p (.mixing (!q) y) (a 3) (t 3) *
    external (k 0) true (a 0) (t 0) *
    external (k 1) x (a 2) (t 2) *
    external (k 2) true (a 1) (t 1) *
    external (k 3) y (a 3) (t 3) *
    (prop p (k 0 + k 1) a t 0 1 * prop p (k 1) a t 0 2 * prop p (k 3) a t 1 3 +
      (if both then prop p (k 0 + k 3) a t 0 1 * prop p (k 3) a t 0 3 *
        prop p (k 1) a t 1 2 else 0))

theorem diagramC (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (x y both : Bool)
    (pos : 0 < mag (k 0 + k 1) ∧ 0 < mag (k 1) ∧ 0 < mag (k 3) ∧ (both = true → 0 < mag (k 0 + k 3))) :
    Checked w C (input p (f 0) (specC k q x y both)) (rhsC p k q x y both) := by
  apply verify h w validC
  · intro r k' he
    simp only [specC] at he
    rcases pos with ⟨h1,h2,h3,h4⟩
    split at he <;> simp_all
  · intro a t
    cases both <;> simp [reading, C, specC, rhsC, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign, zero_edge] <;> ring

/-- (d) The three hard legs and each of the two soft mixings. -/
def specD (k : Mom) (q : Bool) (y : Bool) : Spec 2 where
  V := ![.contact q, .mixing (!q) y]
  k := k
  dot
    | 0 => false
    | 1 => false
    | 2 => false
    | 3 => y
    | _ => false
  internal
    | 0 => some (k 3)
    | _ => none

def rhsD (p : Model) (k : Mom) (q : Bool) (y : Bool) (a : Signs 2) (t : Times 2) :=
  6 * ins p (.contact q) (a 0) (t 0) *
    ins p (.mixing (!q) y) (a 1) (t 1) *
    external (k 0) false (a 0) (t 0) *
    external (k 1) false (a 0) (t 0) *
    external (k 2) false (a 0) (t 0) *
    external (k 3) y (a 1) (t 1) *
    prop p (k 3) a t 0 1

theorem diagramD (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (y : Bool)
    (pos : 0 < mag (k 3)) :
    Checked w D (input p (f 0) (specD k q y)) (rhsD p k q y) := by
  apply verify h w validD
  · intro r k' he
    simp only [specD] at he
    split at he <;> simp_all
  · intro a t
    simp [reading, D, specD, rhsD, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

/-- (e) The neutral quartic and the hard and soft mixings. -/
def specE (k : Mom) (q : Bool) (s x y : Bool) : Spec 3 where
  V := ![.neutral s (k 0) (k 1), .mixing q x, .mixing (!q) y]
  k := k
  dot
    | 0 => !s
    | 1 => !s
    | 2 => x
    | 3 => y
    | _ => false
  internal
    | 1 => some (k 2)
    | 2 => some (k 3)
    | _ => none

def rhsE (p : Model) (k : Mom) (q : Bool) (s x y : Bool) (a : Signs 3) (t : Times 3) :=
  2 * ins p (.neutral s (k 0) (k 1)) (a 0) (t 0) *
    ins p (.mixing q x) (a 1) (t 1) *
    ins p (.mixing (!q) y) (a 2) (t 2) *
    external (k 0) (!s) (a 0) (t 0) *
    external (k 1) (!s) (a 0) (t 0) *
    external (k 2) x (a 1) (t 1) *
    external (k 3) y (a 2) (t 2) *
    prop p (k 2) a t 0 1 * prop p (k 3) a t 0 2

theorem diagramE (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (s x y : Bool)
    (pos : 0 < mag (k 2) ∧ 0 < mag (k 3)) :
    Checked w E (input p (f 0) (specE k q s x y)) (rhsE p k q s x y) := by
  apply verify h w validE
  · intro r k' he
    simp only [specE] at he
    rcases pos with ⟨h1,h2⟩
    split at he <;> simp_all
  · intro a t
    simp [reading, E, specE, rhsE, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

/-- Squeezed (a), including derivative interactions at both ends. -/
def specT (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) : Spec 2 where
  V := ![.charged q x (k 0) (k 1), .mixing (!q) y]
  k := k
  dot
    | 0 => timeFlag x
    | 1 => timeFlag x
    | 2 => y
    | _ => false
  internal
    | 0 => some (k 2)
    | _ => none

def rhsT (p : Model) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) (a : Signs 2) (t : Times 2) :=
  2 * ins p (.charged q x (k 0) (k 1)) (a 0) (t 0) *
    ins p (.mixing (!q) y) (a 1) (t 1) *
    external (k 0) (timeFlag x) (a 0) (t 0) *
    external (k 1) (timeFlag x) (a 0) (t 0) *
    external (k 2) y (a 1) (t 1) *
    prop p (k 2) a t 0 1

theorem diagramT (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool)
    (pos : 0 < mag (k 2)) :
    Checked w T (input p (f 0) (specT k q x y)) (rhsT p k q x y) := by
  apply verify h w validT
  · intro r k' he
    simp only [specT] at he
    split at he <;> simp_all
  · intro a t
    simp [reading, T, specT, rhsT, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

/-- Squeezed (b), with the hard mixing on leg 2. -/
def specU (k : Mom) (q : Bool) (x y : Bool) : Spec 3 where
  V := ![.current, .mixing q x, .mixing (!q) y]
  k := k
  dot
    | 0 => true
    | 1 => x
    | 2 => y
    | _ => false
  internal
    | 1 => some (k 1)
    | 2 => some (k 2)
    | _ => none

def rhsU (p : Model) (k : Mom) (q : Bool) (x y : Bool) (a : Signs 3) (t : Times 3) :=
  ins p (.current) (a 0) (t 0) *
    ins p (.mixing q x) (a 1) (t 1) *
    ins p (.mixing (!q) y) (a 2) (t 2) *
    external (k 0) true (a 0) (t 0) *
    external (k 1) x (a 1) (t 1) *
    external (k 2) y (a 2) (t 2) *
    prop p (k 1) a t 0 1 * prop p (k 2) a t 0 2

theorem diagramU (h : EOM p g pot f v) (w : Cutoffs) (k : Mom) (q : Bool) (x y : Bool)
    (pos : 0 < mag (k 1) ∧ 0 < mag (k 2)) :
    Checked w U (input p (f 0) (specU k q x y)) (rhsU p k q x y) := by
  apply verify h w validU
  · intro r k' he
    simp only [specU] at he
    rcases pos with ⟨h1,h2⟩
    split at he <;> simp_all
  · intro a t
    simp [reading, U, specU, rhsU, vertexProduct, output, bond, prop, ins,
      Fin.prod_univ_succ, modeAt, phase_sign]; ring

end MWZ.Window
