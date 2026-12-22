module
public import MWZ.SwitchingOrder
/-! Actual source for the two SK sums, with the damping differentiated only where it occurs. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

lemma eq_add {U V : ℂ → ℂ} (u : Differentiable ℂ U) (v : Differentiable ℂ V)
    (M : ℂ → ℂ) (z : ℂ) :
    eqOp M (fun x => U x+V x) z = eqOp M U z + eqOp M V z := by
  have h : deriv (fun x => U x+V x) = fun x => deriv U x + deriv V x :=
    funext fun x => ((u x).hasDerivAt.add (v x).hasDerivAt).deriv
  unfold eqOp
  have c : deriv (fun x => deriv U x+deriv V x) z = _ :=
    ((u.deriv z).hasDerivAt.add (v.deriv z).hasDerivAt).deriv
  rw [h, c]
  ring

variable (p : Model) (hj : 0<mag j) (g : Path w) (d : ℝ) (a : Bool)
include hj in
lemma on_source (y : Bool) (z : ℂ) :
    eqOp (LogPlane.V (mag j) p.m) (fun x => child g p j d a true y x +
      child g p j d a false y x) z =
      exp (d * eta z) * interaction p z (.mixing false y) * LogPlane.lamp a j y z := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have u := answer_eq hj hm (LogPlane.mix p true d false j y).diff
    (g.z true w.a) (g.z true w.b) z a true
  have v := answer_eq hj hm (LogPlane.mix p false d false j y).diff
    (g.z false w.a) (g.z false w.b) z a false
  rw [eq_add (child_diff g p j d a true y) (child_diff g p j d a false y),child,child,u,v]
  have nz : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero z)
  cases a <;> simp only [MWZ.sign,LogPlane.mix,volumeTerm,↓reduceIte,Bool.false_eq_true,
    Bool.true_eq_false,zero_add,add_zero] <;> field_simp <;> ring_nf <;> simp [I_sq]

include hj in
theorem driven (z : ℂ) :
    eqOp (LogPlane.V (mag j) p.m) (wave g p j d a) z =
      exp (d*eta z) * Fields.drive p (exp (-ix p.l*z)) (LogPlane.lamp a j false z)
        (eta z * LogPlane.lamp a j true z) := by
  have h (y : Bool) : Differentiable ℂ (fun x => child g p j d a true y x +
      child g p j d a false y x) := (child_diff g p j d a true y).add (child_diff g p j d a false y)
  unfold wave
  rw [eq_add (h false) (h true), on_source p hj g d a false, on_source p hj g d a true]
  have tw : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [tw,Fields.drive,interaction,phaseAt,Window.charge,ix,show (p.l:ℂ)*z*(-I) = -((p.l:ℂ)*I)*z by ring]
  ring
end MWZ.Switching
