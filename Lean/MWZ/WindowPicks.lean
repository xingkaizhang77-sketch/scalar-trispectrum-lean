module
public import MWZ.WindowRouting

/-! Package the seven results so one can sum over interactions,
orientations and external assignments without losing per-branch statements. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Window

inductive Pick where
  | a (x y : Option Bool)
  | b (x : Option Bool) (y : Bool)
  | c (x y both : Bool)
  | d (y : Bool)
  | e (s x y : Bool)
  | t (x : Option Bool) (y : Bool)
  | u (x y : Bool)
  deriving DecidableEq

structure Job where
  n : ℕ
  L : Layout n
  s : Spec n
  F : Model → Signs n → Times n → ℂ
  both : Bool
  side : ℕ → Fin n → Bool

def Pick.make (k : Mom) (q : Bool) : Pick → Job
  | .a x y => ⟨2, A, specA k q x y, fun p => rhsA p k q x y, true, cutA⟩
  | .b x y => ⟨3, B, specB k q x y, fun p => rhsB p k q x y, true, cutB⟩
  | .c x y both => ⟨4, C, specC k q x y both, fun p => rhsC p k q x y both, both, cutC⟩
  | .d y => ⟨2, D, specD k q y, fun p => rhsD p k q y, true, cutD⟩
  | .e s x y => ⟨3, E, specE k q s x y, fun p => rhsE p k q s x y, true, cutE⟩
  | .t x y => ⟨2, T, specT k q x y, fun p => rhsT p k q x y, true, cutD⟩
  | .u x y => ⟨3, U, specU k q x y, fun p => rhsU p k q x y, true, cutE⟩

def Pick.regular (k : Mom) : Pick → Prop
  | .a _ _ => 0 < mag (k 0 + k 1)
  | .b _ _ => 0 < mag (k 0 + k 1) ∧ 0 < mag (k 3)
  | .c _ _ both => 0 < mag (k 0 + k 1) ∧ 0 < mag (k 1) ∧ 0 < mag (k 3) ∧ (both = true → 0 < mag (k 0 + k 3))
  | .d _ => 0 < mag (k 3)
  | .e _ _ _ => 0 < mag (k 2) ∧ 0 < mag (k 3)
  | .t _ _ => 0 < mag (k 2)
  | .u _ _ => 0 < mag (k 1) ∧ 0 < mag (k 2)

def Job.ok (j : Job) (w : Cutoffs) (p : Model) (b : ℂ) (q : Bool) :=
  Matched q j.both j.L j.s j.side ∧ Checked w j.L (input p b j.s) (j.F p)

theorem Pick.check {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (w : Cutoffs) (k : Mom) (q : Bool) (d : Pick) (hk : d.regular k) :
    (d.make k q).ok w p (f 0) q := by
  cases d with
  | a x y => exact ⟨matchA k q x y, diagramA h w k q x y hk⟩
  | b x y => exact ⟨matchB k q x y, diagramB h w k q x y hk⟩
  | c x y both => exact ⟨matchC k q x y both, diagramC h w k q x y both hk⟩
  | d y => exact ⟨matchD k q y, diagramD h w k q y hk⟩
  | e s x y => exact ⟨matchE k q s x y, diagramE h w k q s x y hk⟩
  | t x y => exact ⟨matchT k q x y, diagramT h w k q x y hk⟩
  | u x y => exact ⟨matchU k q x y, diagramU h w k q x y hk⟩

/-- Keep the input computation independent of the target integrands. -/
def Pick.start (w : Cutoffs) (p : Model) (b : ℂ) (k : Mom) (q : Bool) : Pick → ℂ
  | .a x y => dyson (window w) A (input p b (specA k q x y))
  | .b x y => dyson (window w) B (input p b (specB k q x y))
  | .c x y both => dyson (window w) C (input p b (specC k q x y both))
  | .d y => dyson (window w) D (input p b (specD k q y))
  | .e s x y => dyson (window w) E (input p b (specE k q s x y))
  | .t x y => dyson (window w) T (input p b (specT k q x y))
  | .u x y => dyson (window w) U (input p b (specU k q x y))

/-- The right hand side has no Wick, Dyson, or Taylor evaluation calls. -/
def Pick.finish (w : Cutoffs) (p : Model) (k : Mom) (q : Bool) : Pick → ℂ
  | .a x y => sk (window w) (rhsA p k q x y)
  | .b x y => sk (window w) (rhsB p k q x y)
  | .c x y both => sk (window w) (rhsC p k q x y both)
  | .d y => sk (window w) (rhsD p k q y)
  | .e s x y => sk (window w) (rhsE p k q s x y)
  | .t x y => sk (window w) (rhsT p k q x y)
  | .u x y => sk (window w) (rhsU p k q x y)

theorem Pick.agree {w : Cutoffs} {p : Model} {b : ℂ} {k : Mom} {q : Bool} {d : Pick}
    (h : (d.make k q).ok w p b q) :
    d.start w p b k q = d.finish w p k q := by
  cases d <;> exact h.2.equality

end MWZ.Window
