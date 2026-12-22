module
public import MWZ.SwitchingCurrent

/-! Green reduction of one mixed endpoint on a finite complex SK contour.
Logarithmic differentiation retains the exact central line including its contact term,
the momentum mismatch and both surfaces. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.LogPlane MWZ.Window
open MWZ.Switching (eqOp trace)
set_option maxHeartbeats 1000000
variable {w : Cutoffs}

def slope (a : Bool) (i : Vec) (z : ℂ) := eta z * LogPlane.lamp a i true z

theorem slope_der (a : Bool) (i : Vec) (z : ℂ) :
    HasDerivAt (slope a i)
      (3 * slope a i z - ((mag i:ℂ)*eta z)^2 * LogPlane.lamp a i false z) z := by
  have D : HasDerivAt eta (eta z) z := (Complex.hasDerivAt_exp z).neg
  have R := ((D.const_mul (-I*(mag i:ℂ)*Dyson.branchSign a)).cexp).const_mul (extNorm (mag i))
  apply (D.mul ((D.const_mul ((mag i:ℂ)^2)).mul R)).congr_deriv
  simp only [Pi.mul_apply,slope,LogPlane.lamp,ite_true,Bool.false_eq_true,ite_false]
  ring

def volumeZ (z : ℂ) := ((eta z)^3)⁻¹
lemma vol_der (z : ℂ) : HasDerivAt volumeZ (-3 * volumeZ z) z := by
  have D : HasDerivAt eta (eta z) z := (Complex.hasDerivAt_exp z).neg
  have E := neg_ne_zero.mpr (exp_ne_zero z)
  have ez : eta z ≠ 0 := E
  apply ((D.pow 3).inv (pow_ne_zero 3 ez)).congr_deriv
  simp only [Pi.pow_apply,volumeZ]
  field_simp
  ring

def flux (a : Bool) (i : Vec) (S G : ℂ → ℂ) (z : ℂ) :=
  volumeZ z * (G z * (deriv S z * LogPlane.lamp a i false z + S z * slope a i z)
    - deriv G z * S z * LogPlane.lamp a i false z)

def body (a : Bool) (i : Vec) (s r m : ℝ) (S G : ℂ → ℂ) (z : ℂ) :=
  let K := LogPlane.lamp a i false z
  volumeZ z * (2 * deriv S z * slope a i z * G z +
    (((r:ℂ)^2 - (mag i:ℂ)^2 - (s:ℂ)^2) * (eta z)^2 * S z * K * G z) +
    eqOp (LogPlane.V s m) S z * K * G z - eqOp (LogPlane.V r m) G z * S z * K)

variable (a : Bool) (i : Vec) (s r m : ℝ) {S G : ℂ → ℂ}
theorem flux_der (dS : Differentiable ℂ S) (dG : Differentiable ℂ G) (z : ℂ) :
    HasDerivAt (flux a i S G) (body a i s r m S G z) z := by
  have d := (dS z).hasDerivAt
  have g := (dG z).hasDerivAt
  have k : HasDerivAt (LogPlane.lamp a i false) (slope a i z) z := Switching.light_der a i z
  have v := (((dS.deriv z).hasDerivAt.mul k).add (d.mul (slope_der a i z)))
  apply ((vol_der z).mul ((g.mul v).sub (((dG.deriv z).hasDerivAt.mul d).mul k))).congr_deriv
  simp only [body,eqOp,LogPlane.V,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem green (g : Path w) (hw : w.a≤w.b)
    (dS : Differentiable ℂ S) (dG : Differentiable ℂ G) :
    trace g a (body a i s r m S G) =
    flux a i S G (g.z a w.b) - flux a i S G (g.z a w.a) := by
  have h (z : ℂ) := flux_der a i s r m dS dG z
  have t : Differentiable ℂ (flux a i S G) := fun z => (h z).differentiableAt
  have hB : Differentiable ℂ (body a i s r m S G) := by
    rw [← funext (fun z => (h z).deriv)]
    exact t.deriv
  have u : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  unfold trace
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => flux a i S G (g.z a x))
    _ (g.regular a hB u)
  intro x hx
  exact ((h _).comp x (g.der a x (u hx))).congr_deriv (mul_comm _ _)
end MWZ.BDOrderA
