module
public import MWZ.SwitchingWave
public import MWZ.FieldFuture
/-! Move the log derivative off the exact mixed propagator, leaving both endpoint evaluations. This is a complex-time identity before either cutoff is moved. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (j : Vec) (e v : ℝ) (G : ℂ → ℂ)
def cover (z : ℂ) := exp (e*eta z) * exp ((Δ v-2)*z)
def edgeTerm (z : ℂ) :=
  cover e v z * (2*I*p.Λ) * LogPlane.lamp a j false z * G z
def reduced (z : ℂ) :=
  let K := LogPlane.lamp a j false z
  let R := eta z * LogPlane.lamp a j true z
  cover e v z * ((2*I*p.Λ) * (((2*Δ v-2+e*eta z)*K+R) * G z) +
    p.BG*(Δ v+ix p.l) * exp (-ix p.l*z) * (K*K))

def density (z : ℂ) :=
  cover e v z * Fields.P p (Δ v) (exp (-ix p.l*z)) (LogPlane.lamp a j false z) (G z) (deriv G z)

lemma light_der (z : ℂ) :
    HasDerivAt (LogPlane.lamp a j false) (eta z * LogPlane.lamp a j true z) z := by
  have D : HasDerivAt eta (eta z) z := (Complex.hasDerivAt_exp z).neg
  have L := (D.const_mul (Dyson.branchSign a)).const_mul (I*(mag j:ℂ))
  have R := ((D.const_mul (-I*(mag j:ℂ)*Dyson.branchSign a)).cexp).const_mul (extNorm (mag j))
  apply ((L.const_add 1).mul R).congr_deriv
  simp only [LogPlane.lamp,ite_true]
  cases a <;> simp only [Dyson.branchSign,ite_true,Bool.false_eq_true,ite_false] <;>
    ring_nf <;> simp only [I_sq] <;> ring

lemma cover_der (z : ℂ) :
    HasDerivAt (cover e v) (cover e v z * (Δ v-2+e*eta z)) z := by
  have D : HasDerivAt eta (eta z) z := (Complex.hasDerivAt_exp z).neg
  apply (((D.const_mul (e:ℂ)).cexp).mul (((hasDerivAt_id' z).const_mul (Δ v-2)).cexp)).congr_deriv
  unfold cover
  ring

lemma identity (hg : Differentiable ℂ G) (z : ℂ) :
    HasDerivAt (edgeTerm p a j e v G) (reduced p a j e v G z - density p a j e v G z) z := by
  apply ((((cover_der e v z).mul_const (2*I*p.Λ)).mul (light_der a j z)).mul
    (hg z).hasDerivAt).congr_deriv
  simp only [reduced,density,Fields.P,Pi.mul_apply]
  ring

def trace (g : Path w) (a : Bool) (f : ℂ → ℂ) :=
  ∫ x in w.a..w.b, g.d a x * f (g.z a x)

lemma reduced_diff (hg : Differentiable ℂ G) :
    Differentiable ℂ (reduced p a j e v G) := by
  have l := light_diff a j false
  have r := light_diff a j true
  have c : Differentiable ℂ (cover e v) := fun z => (cover_der e v z).differentiableAt
  have u : Differentiable ℂ eta := fun z => (Complex.hasDerivAt_exp z).neg.differentiableAt
  unfold reduced
  fun_prop

theorem by_parts (g : Path w) (hw : w.a≤w.b) (hg : Differentiable ℂ G) :
    trace g a (density p a j e v G) =
    trace g a (reduced p a j e v G) -
    (edgeTerm p a j e v G (g.z a w.b) - edgeTerm p a j e v G (g.z a w.a)) := by
  let H := edgeTerm p a j e v G
  have d : Differentiable ℂ H := fun z => (identity p a j e v G hg z).differentiableAt
  have m : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  have y : ∀ z, density p a j e v G z = reduced p a j e v G z - deriv H z := by
    intro z
    rw [show deriv H z = _ from (identity p a j e v G hg z).deriv]
    ring
  have z := g.regular a d.deriv m
  have t : trace g a (deriv H) = H (g.z a w.b) - H (g.z a w.a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => H (g.z a x)) _ z
    intro x hx
    exact (((d _).hasDerivAt).comp x (g.der a x (m hx))).congr_deriv (mul_comm _ _)
  rw [← show trace g a (deriv H) = _ from t]
  unfold trace
  simp_rw [y,mul_sub]
  exact intervalIntegral.integral_sub (g.regular a (reduced_diff p a j e v G hg) m) z
end MWZ.Switching
