module
public import MWZ.SwitchingCircle
/-! Exact initial derivative. The moving-limit terms cancel before estimating the remaining integral. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable {L R U V F : ℂ → ℂ}
lemma chain_slope (dl : Differentiable ℂ L) (dr : Differentiable ℂ R)
    (du : Differentiable ℂ U) (dv : Differentiable ℂ V) (df : Differentiable ℂ F)
    (tie : ∀ t, L t*U t = R t*V t) (x y z : ℂ) :
    deriv (chain L R U V F x y) z = chain (deriv L) (deriv R) U V F x y z := by
  let A := fun z => prim (fun t => F t*U t) z - prim (fun t => F t*U t) x
  let B := fun z => prim (fun t => F t*V t) y - prim (fun t => F t*V t) z
  have u : HasDerivAt A (F z*U z) z := (LogPlane.primitive (df.mul du) z).sub_const _
  have v : HasDerivAt B (-(F z*V z)) z := (LogPlane.primitive (df.mul dv) z).const_sub _
  apply HasDerivAt.deriv
  apply (((dl z).hasDerivAt.mul u).add ((dr z).hasDerivAt.mul v)).congr_deriv
  change _ = deriv L z*A z + deriv R z*B z
  linear_combination F z * tie z

lemma bad_diff (a : Bool) (k m : ℝ) : Differentiable ℂ (Ray.bad a k m) := by
  cases a
  · exact neg_diff _ _
  · exact pos_diff _ _

lemma early (g : Path w) (a b : Bool) (k m : ℝ) (df : Differentiable ℂ F) :
    deriv (answer a b k m F (g.z b w.a) (g.z b w.b)) (g.z a w.a) =
      deriv (Ray.good a k m) (g.z a w.a) *
        (prim (fun z => F z * Ray.bad a k m z) (g.z b w.b) -
         prim (fun z => F z * Ray.bad a k m z) (g.z b w.a)) := by
  have l := pos_diff k m
  have r := neg_diff k m
  cases a <;> cases b
  · exact (chain_slope r l l r df (fun _ => mul_comm _ _) _ _ _).trans
      (by simp only [chain,sub_self,mul_zero,zero_add];rfl)
  · exact (chain_slope l l r r df (fun _ => rfl) _ _ _).trans
      (by unfold chain; rw [← mul_add,sub_add_sub_cancel'];rfl)
  · exact (chain_slope r r l l df (fun _ => rfl) _ _ _).trans
      (by unfold chain; rw [← mul_add,sub_add_sub_cancel'];rfl)
  · exact (chain_slope l r r l df (fun _ => mul_comm _ _) _ _ _).trans
      (by simp only [chain,sub_self,mul_zero,zero_add];rfl)

lemma initial_integral (g : Path w) (hw : w.a≤w.b) (p : Model) (j : Vec) (a b y : Bool) (d : ℝ) :
    deriv (child g p j d a b y) (g.z a w.a) =
      deriv (Ray.good a (mag j) p.m) (g.z a w.a) *
      ∫ t, node g b (LogPlane.mix p b d false j y) t *
        Ray.bad a (mag j) p.m (g.z b t) ∂window w := by
  rw [child,early _ _ _ _ _ (LogPlane.mix p b d false j y).diff,
    ← g.eval b (f:=fun z => (LogPlane.mix p b d false j y).f z * Ray.bad a (mag j) p.m z) hw ((LogPlane.mix p b d false j y).diff.mul (bad_diff a _ _))]
  simp only [node,mul_assoc]
end MWZ.Switching
