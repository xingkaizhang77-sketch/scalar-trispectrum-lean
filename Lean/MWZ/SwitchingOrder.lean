module
public import MWZ.SwitchingJump
/-! The contact term from differentiating each of the four ordered or unordered SK contractions. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

def eqOp (V : ℂ → ℂ) (G : ℂ → ℂ) (z : ℂ) :=
  deriv (deriv G) z - 3 * deriv G z + V z * G z

variable {L R U V F M : ℂ → ℂ}
def chain (L R U V F : ℂ → ℂ) (x y z : ℂ) :=
  L z * (prim (fun t => F t*U t) z - prim (fun t => F t*U t) x) +
  R z * (prim (fun t => F t*V t) y - prim (fun t => F t*V t) z)

lemma action (dl : Differentiable ℂ L) (dr : Differentiable ℂ R)
    (du : Differentiable ℂ U) (dv : Differentiable ℂ V) (df : Differentiable ℂ F)
    (tie : ∀ t, L t*U t = R t*V t) (x y z : ℂ)
    (sl : HasDerivAt (deriv L) (3*deriv L z - M z*L z) z)
    (sr : HasDerivAt (deriv R) (3*deriv R z - M z*R z) z) :
    eqOp M (chain L R U V F x y) z =
      (deriv L z * U z - deriv R z * V z) * F z := by
  let A := fun z => prim (fun t => F t*U t) z - prim (fun t => F t*U t) x
  let B := fun z => prim (fun t => F t*V t) y - prim (fun t => F t*V t) z
  have a (t : ℂ) : HasDerivAt A (F t*U t) t :=
    (LogPlane.primitive (df.mul du) t).sub_const _
  have b (t : ℂ) : HasDerivAt B (-(F t*V t)) t :=
    (LogPlane.primitive (df.mul dv) t).const_sub _
  have q : deriv (chain L R U V F x y) = fun t => deriv L t*A t+deriv R t*B t := by
    funext t
    apply HasDerivAt.deriv
    apply ((((dl t).hasDerivAt.mul (a t))).add ((dr t).hasDerivAt.mul (b t))).congr_deriv
    linear_combination F t * tie t
  have j := ((sl.mul (a z)).add (sr.mul (b z))).deriv
  unfold eqOp
  rw [q]
  change deriv (deriv L * A + deriv R * B) z - _ + _ = _
  rw [j]
  change _ - _ + M z * (L z*A z+R z*B z) = _
  ring

open QFT.InIn
lemma answer_eq {k m : ℝ} (hk : 0<k) (hm : m≠0) (df : Differentiable ℂ F)
    (x y z : ℂ) (a b : Bool) :
    eqOp (LogPlane.V k m) (answer a b k m F x y) z =
      if a=b then MWZ.sign a * (-I * (eta z)^3) * F z else 0 := by
  have l := pos_diff k m
  have r := neg_diff k m
  have p := pos_ode hk hm z
  have q := neg_ode hk hm z
  cases a <;> cases b
  · exact (action r l l r df (fun _ => mul_comm _ _) x y z q p).trans (by
      rw [← jump hk hm];simp only [MWZ.sign,ite_true,Bool.false_eq_true,ite_false];ring)
  · exact (action l l r r df (fun _ => rfl) x y z p p).trans (by simp)
  · exact (action r r l l df (fun _ => rfl) x y z q q).trans (by simp)
  · exact (action l r r l df (fun _ => mul_comm _ _) x y z p q).trans (by
      rw [← jump hk hm];simp [MWZ.sign])
end MWZ.Switching
