module
public import Clock.ResponseIntegral
/-! Adjoint equations for the signed moments of the mixed line in (B.14).
The source is an ordinary one-vertex integral. Both endpoints are kept. -/
open Complex MeasureTheory Set
@[expose] public noncomputable section
namespace Clock.Bulk.Sample
open InIn

variable {z t : ℂ} {p q r : ℝ} (A : Sample z t p q r)

def weight (j : ℕ) : Wave := fun x =>
  A.w.S x * (A.s*x)^j * A.E x * A.F x

def logSlope (j : ℕ) : Wave := fun x =>
  z + j - I*((p:ℂ)+q)*(A.s*x)

def concomitant (j : ℕ) : Wave := fun x =>
  A.weight j x * (A.G.f x * A.logSlope j x - x*A.G.v x) / (x:ℂ)^3

def sourceMono (j : ℕ) : Wave := fun x =>
  (A.s*x)^j * A.E x * A.F x * A.U.f x

def forcing (j : ℕ) := A.w.avg (A.sourceMono j)

lemma weight_deriv (j : ℕ) (x : ℝ) (hx : x < 0) :
    HasDerivAt (A.weight (j+1)) (A.weight (j+1) x * A.logSlope (j+1) x / x) x := by
  have hp : HasDerivAt A.E (-I*p*A.s*A.E x) x := plane_deriv p _ _ _
  have hq : HasDerivAt A.F (-I*q*A.s*A.F x) x := plane_deriv q _ _ _
  apply ((((A.w.soft x hx).mul (((dreal x).const_mul A.s).pow (j+1))).mul hp).mul hq).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne
  simp only [weight,logSlope,Pi.mul_apply,Pi.pow_apply,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

def C₀ (j : ℕ) (z : ℂ) := (j:ℂ)*(2*z+j-3)
def C₁ (j : ℕ) (z a : ℂ) := -2*I*a*(z+j-1)
def C₂ (a r : ℂ) := r^2-a^2

def recurrence (j : ℕ) : Wave :=
  C₀ j z • A.mono j + C₁ j z (p+q) • A.mono (j+1) +
    C₂ (p+q) r • A.mono (j+2) + I • (A.w.P * A.sourceMono j)

private lemma polynomial_coeff (j : ℕ) (x : ℝ) :
    (A.logSlope j x)^2 - 3*A.logSlope j x - I*((p:ℂ)+q)*(A.s*x) +
      potential A.U.k z x =
    C₀ j z + C₁ j z (p+q)*(A.s*x) + C₂ (p+q) r*(A.s*x)^2 := by
  simp only [logSlope,C₀,C₁,C₂,U,light,potential]
  ring_nf
  simp only [I_sq,A.sign]
  ring

private lemma identity (j : ℕ) (x : ℝ) :
    A.weight j x * (A.G.f x * ((A.logSlope j x)^2 - 3*A.logSlope j x -
        I*((p:ℂ)+q)*(A.s*x) + potential A.U.k z x) - charge A.w A.U x) =
      A.w.S x * A.recurrence j x := by
  rw [A.polynomial_coeff]
  simp only [weight,recurrence,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    Pi.mul_apply,mono,sourceMono,charge,pow_succ]
  ring

lemma concomitant_deriv (j : ℕ) (x : ℝ) (hx : x < 0) :
    HasDerivAt (A.concomitant (j+1))
      ((-1/(x:ℂ))^4*A.w.S x*A.recurrence (j+1) x) x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  have hl : HasDerivAt (A.logSlope (j+1)) (-(I*((p:ℂ)+q)*A.s)) x := by
    apply (((dreal x).const_mul A.s).const_mul (I*((p:ℂ)+q)) |>.const_sub
      (z + ((j+1:ℕ):ℂ))).congr_deriv
    ring
  apply (((A.weight_deriv j x hx).mul (((A.G.first x hx).mul hl).sub
    ((dreal x).mul (A.G.second x hx)))).div ((dreal x).pow 3) (pow_ne_zero _ hn)).congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  rw [mul_assoc ((-1/(x:ℂ))^4),← A.identity]
  field_simp
  ring

lemma source_regular (j : ℕ) : Bulk.Reg (A.sourceMono j) :=
  ((((continuousOn_const.mul continuous_ofReal.continuousOn).pow j).mul A.ce).mul A.cf).mul A.U.cf

/-- A hierarchy before any regulator limit or large-mass approximation. -/
theorem adjoint (j : ℕ) :
    C₀ (j+1) z * A.moment (j+1) + C₁ (j+1) z (p+q) * A.moment (j+1+1) +
      C₂ (p+q) r * A.moment (j+1+2) =
    -I * A.forcing (j+1) + A.w.edge (A.concomitant (j+1)) := by
  let k := j+1
  have a := (A.regular k).const_smul (C₀ k z)
  have b := (A.regular (k+1)).const_smul (C₁ k z (p+q))
  have c := (A.regular (k+2)).const_smul (C₂ (p+q) r)
  have d := (A.w.cp.mul (A.source_regular k)).const_smul I
  have h : Bulk.Reg (A.recurrence k) := ((a.add b).add c).add d
  have ca : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have e : A.w.mass (A.recurrence k) = A.w.edge (A.concomitant k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => A.concomitant_deriv j x (A.w.neg hx))
      (((((ca.pow 4).mul A.w.cs).mul h).mono A.w.neg).intervalIntegrable)
  rw [recurrence,mass_add _ ((a.add b).add c) d,mass_add _ (a.add b) c,
    mass_add _ a b,mass_scale,mass_scale,mass_scale,mass_scale,mass_phase] at e
  unfold moment forcing
  unfold k at e
  linear_combination e

end Clock.Bulk.Sample
