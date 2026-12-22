module
public import MWZ.GeneralRotation

/-! On the physical external assignment, the change of axes preserves
both the inputs of the Dyson expansion and the Feynman integrands.
All external permutations and both Wick routings of C are included. -/
open Clock
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window

/-- Equality before summing SK signs or integrating times. The weights
include Taylor coefficients from the action, boundary legs and internal
modes. The other equality compares the explicit integrands. -/
def SameRow (K L : Mom) (p : Model) (z : ℂ) (b : Bool) : Pick → Prop
  | .a x y => input p z (specA K b x y) = input p z (specA L b x y) ∧
    rhsA p K b x y = rhsA p L b x y
  | .b x y => input p z (specB K b x y) = input p z (specB L b x y) ∧
    rhsB p K b x y = rhsB p L b x y
  | .c x y c => input p z (specC K b x y c) = input p z (specC L b x y c) ∧
    rhsC p K b x y c = rhsC p L b x y c
  | .d y => input p z (specD K b y) = input p z (specD L b y) ∧
    rhsD p K b y = rhsD p L b y
  | .e d x y => input p z (specE K b d x y) = input p z (specE L b d x y) ∧
    rhsE p K b d x y = rhsE p L b d x y
  | .t x y => input p z (specT K b x y) = input p z (specT L b x y) ∧
    rhsT p K b x y = rhsT p L b x y
  | .u x y => input p z (specU K b x y) = input p z (specU L b x y) ∧
    rhsU p K b x y = rhsU p L b x y

structure WickEquivalent (K L : Mom) : Prop where
  row : ∀ (i : Item) p z, SameRow (i.reroute K) (i.reroute L) p z i.q i.d
  integrals : ∀ S w p, Window.integrals S w p K = Window.integrals S w p L
  orders : ∀ S w p z, Window.orders S w p z K = Window.orders S w p z L

private lemma weights {n : ℕ} {u v : Weights n}
    (a : ∀ j t, u.V j t = v.V j t) (b : ∀ i, u.K i = v.K i)
    (c : ∀ r, u.h r = v.h r) : u = v := by
  cases u
  cases v
  congr 1
  · exact funext fun j => funext (a j)
  · exact funext b
  · exact funext c

private lemma charged (q : ℝ) (v i j : Vec) (p : Model) (a b : Bool) (t : ℝ) (x : Option Bool) :
    ins p (.charged b x (turn q v i) (turn q v j)) a t =
      ins p (.charged b x i j) a t := by
  cases x <;> simp [ins,factor,fac,turn_dot]

private lemma neutral (q : ℝ) (v i j : Vec) (p : Model) (a b : Bool) (t : ℝ) :
    ins p (.neutral b (turn q v i) (turn q v j)) a t =
      ins p (.neutral b i j) a t := by
  simp [ins,factor,fac,turn_dot]

set_option maxHeartbeats 1400000 in
private theorem turn_row (q : ℝ) (v : Vec) (K : Mom)
    (p : Model) (z : ℂ) (b : Bool) (d : Pick) :
    SameRow (fun i => turn q v (K i)) K p z b d := by
  cases d <;> constructor
  all_goals
    first
    | funext a t
      simp only [rhsA,rhsB,rhsC,rhsD,rhsE,rhsT,rhsU,external,charged,neutral,prop,← map_add,turn_mag]
    | apply weights
      · intro j t
        fin_cases j <;> simp [input,specA,specB,specC,specD,specE,specT,specU,
          sample,fac,turn_dot]
      · intro i
        funext a t
        simp [input,specA,specB,specC,specD,specE,specT,specU,external,turn_mag]
      · intro r
        simp only [input,specA,specB,specC,specD,specE,specT,specU]
        split <;> (try split_ifs) <;> simp [modeAt,← map_add,turn_mag]


theorem SameRow.apply {K L : Mom} {p : Model} {z : ℂ} {b : Bool} {d : Pick}
    (h : SameRow K L p z b d) (w : Bulk.Cutoffs) :
    d.finish w p K b = d.finish w p L b ∧ d.start w p z K b = d.start w p z L b := by
  cases d <;> simp only [SameRow] at h <;> simp only [Pick.finish,Pick.start,h.1,h.2,and_self]

theorem Rotated.wick {X Y : ℝ → Mom} {s : ℝ → Vec} {x y z : ℝ}
    (h : Rotated X s Y x y z) {q : ℝ} (hq : 0<q) :
    WickEquivalent (Attach.route (Y q) q) (withSoft (X q) (s q)) := by
  have row (i : Item) (p : Model) (B : ℂ) :
      SameRow (i.reroute (Attach.route (Y q) q)) (i.reroute (withSoft (X q) (s q))) p B i.q i.d := by
    have e : i.reroute (Attach.route (Y q) q) =
        (fun n => turn q (s q) (i.reroute (withSoft (X q) (s q)) n)) := by
      funext n
      exact h.route hq _
    rw [e]
    exact turn_row ..
  refine ⟨row,?_,?_⟩
  · intro S w p
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun i _ => ((row i p p.BG).apply w).1
  · intro S w p B
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun i _ => ((row i p B).apply w).2

end MWZ.General
