module
public import MWZ.SwitchingSource
public import MWZ.RaySwitch
/-! Differentiate the field-change primitive on each complex SK path. The mismatch of the two switched sources is kept explicitly. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (v e d : ℝ) (j : Vec)
def factor (e v : ℝ) (z : ℂ) := -(exp (e*eta z) * exp ((Δ v-3)*z))
def boundary (G : ℂ → ℂ) (z : ℂ) :=
  factor e v z * Fields.P p (Δ v) (exp (-ix p.l*z)) (LogPlane.lamp a j false z) (G z) (deriv G z)
def difference (G : ℂ → ℂ) (z : ℂ) :=
  factor e v z * Fields.diff p (Δ v) (((mag j:ℂ)*eta z)^2) (exp (-ix p.l*z))
    (LogPlane.lamp a j false z) (eta z*LogPlane.lamp a j true z) (G z) (deriv G z)
def mismatch (z : ℂ) :=
  let K := LogPlane.lamp a j false z
  let R := eta z*LogPlane.lamp a j true z
  (1-exp (d*eta z)) * (factor e v z * (2*I*p.Λ) * K * Fields.drive p (exp (-ix p.l*z)) K R)

lemma scale (z : ℂ) : factor e v z * eta z = cover e v z := by
  unfold factor eta cover
  rw [neg_mul_neg,mul_assoc,← exp_add]
  congr 2
  ring

lemma factor_der (z : ℂ) :
    HasDerivAt (factor e v) (factor e v z*(Δ v-3)+e*cover e v z) z := by
  have u : HasDerivAt eta (eta z) z := (Complex.hasDerivAt_exp z).neg
  apply ((((u.const_mul (e:ℂ)).cexp).mul (((hasDerivAt_id' z).const_mul (Δ v-3)).cexp)).neg).congr_deriv
  rw [← scale v e z]
  unfold factor
  ring

lemma modified (z : ℂ) (hz : z*(3-z) = (p.m:ℂ)^2+9/4)
    (W X K r G D d : ℂ) :
    (z-3)*Fields.P p z X K G D +
      Fields.dP p z W X K r G D (d*Fields.drive p X K r) =
    Fields.diff p z W X K r G D + (1-d)*(2*I*p.Λ)*K*Fields.drive p X K r := by
  rw [← Fields.identity p z hz]
  unfold Fields.dP
  ring

variable {j : Vec} (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)
include hj hv in
lemma core_der (g : Path w) (z : ℂ) :
    let G := wave g p j d a
    let K := LogPlane.lamp a j false
    let r := eta z*LogPlane.lamp a j true z
    let X := exp (-ix p.l*z)
    HasDerivAt (fun x => Fields.P p (Δ v) (exp (-ix p.l*x)) (K x) (G x) (deriv G x))
      (Fields.dP p (Δ v) (((mag j:ℂ)*eta z)^2) X (K z) r (G z) (deriv G z)
        (exp (d*eta z) * Fields.drive p X (K z) r)) z := by
  dsimp only
  have q := wave_diff g p j d a
  have h := driven p hj g d a z
  unfold eqOp LogPlane.V at h
  rw [Fields.mass p (v:=p.m) rfl,← Fields.mass p hv] at h
  have u := light_der a j z
  have l := (u.const_mul (2*I*p.Λ)).mul
    (((q z).hasDerivAt.const_mul (Δ v)).sub (q.deriv z).hasDerivAt)
  have x := ((hasDerivAt_id' z).const_mul (-ix p.l)).cexp
  apply (l.add ((x.const_mul (p.BG*(Δ v+ix p.l))).mul (u.pow 2))).congr_deriv
  simp only [Fields.dP,Pi.sub_apply,Pi.pow_apply]
  rw [← h]
  ring

include hj hv in
theorem boundary_der (g : Path w) (z : ℂ) :
    let G := wave g p j d a
    HasDerivAt (boundary p a v e j G)
      (difference p a v e j G z + mismatch p a v e d j z + e * density p a j e v G z) z := by
  dsimp only
  apply ((factor_der v e z).mul (core_der p a d hj hv g z)).congr_deriv
  simp only [difference,mismatch,density]
  let G := wave g p j d a
  have q := modified p (Δ v) (Fields.mass p hv) (((mag j:ℂ)*eta z)^2)
    (exp (-ix p.l*z)) (LogPlane.lamp a j false z) (eta z*LogPlane.lamp a j true z)
    (G z) (deriv G z) (exp (d*eta z))
  unfold G at q
  linear_combination factor e v z * q
end MWZ.Switching
