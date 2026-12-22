module
public import MWZ.WindowVertex

/-! Reverse check of the Taylor decomposition. The inputs X and U
are the light wave and its conformal derivative. L and R denote the two
independent components of a polarized gradient pair (before its factor 2).
S,T are independent complex slots for the two heavy charges. -/
open Clock Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window

def quad (k j : Vec) (η : ℝ) (L R : ℂ) :=
  fac false k j η * L + fac true k j η * R

/-- Reassemble the three Taylor polynomials, including the neutral pieces.
The identity holds for arbitrary heavy background, before applying its EOM. -/
def Reconstructs (p : Model) (b : ℂ) : Prop :=
  ∀ (η : ℝ) (k j : Vec) (X U L R S T : ℂ),
    let a := sample p b η
    let Q := quad k j η L R
    Action.mixing p.c p.α p.Λ p.l (z p η) (conj (z p η)) b (conj b) X (U / Dyson.scale η) S T =
      (a (.mixing true false)*X + a (.mixing true true)*U)*S +
      (a (.mixing false false)*X + a (.mixing false true)*U)*T ∧
    Action.cubic p.c p.α p.Λ p.l (z p η) (conj (z p η)) b (conj b) X (U / Dyson.scale η) Q S T =
      (a (.charged true none k j)*X^2 + a (.charged true (some false) k j)*L +
        a (.charged true (some true) k j)*R)*S +
      (a (.charged false none k j)*X^2 + a (.charged false (some false) k j)*L +
        a (.charged false (some true) k j)*R)*T + a .current*U*T*S ∧
    Action.quartic p.c p.α p.Λ (z p η) (conj (z p η)) X Q S T =
      a (.contact true)*X^3*S + a (.contact false)*X^3*T +
        (a (.neutral false k j)*L + a (.neutral true k j)*R)*T*S

set_option maxHeartbeats 1800000 in
theorem reconstruct (p : Model) (b : ℂ) : Reconstructs p b := by
  intro η k j X U L R S T a Q
  refine ⟨?_,?_,?_⟩ <;>
    simp [a,Q,quad,sample,slot,Action.mixing,Action.cubic,Action.quartic] <;> ring

end MWZ.Window
