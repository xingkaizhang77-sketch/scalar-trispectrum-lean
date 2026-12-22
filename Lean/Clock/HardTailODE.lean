module
public import Clock.HardTailReduction
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! The hard line at fixed mixed momentum r obeys a first-order equation in
the sum of external energies a. This identity holds at finite SK cutoffs. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Sample
variable {z t : ℂ} {p q r : ℝ} (A : Sample z t p q r)

/-- Vary the external frequencies with the mode normalization held fixed. -/
def atSum (a : ℝ) : Sample z t (a-q) q r :=
  ⟨A.w,A.A,A.s,A.sign,A.i,A.j,A.k⟩

private def integrand (j : ℕ) (a : ℝ) : Wave := fun x =>
  (-1/(x:ℂ))^4*A.w.S x*(A.atSum a).mono j x

private lemma integrable (j : ℕ) (a : ℝ) :
    IntervalIntegrable (A.integrand j a) volume A.w.a A.w.b := by
  have ca : Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  exact ((((ca.pow 4).mul A.w.cs).mul ((A.atSum a).regular j)).mono A.w.neg).intervalIntegrable

private lemma derivative (j : ℕ) (x a : ℝ) :
    HasDerivAt (fun u => A.integrand j u x) (-I*A.integrand (j+1) a x) a := by
  have h := (((((dreal a).sub_const (q:ℂ)).const_mul (-I)).mul_const A.s).mul_const
    (x:ℂ)).cexp.const_mul A.j
  apply (((h.const_mul ((A.s*x)^j)).mul_const (A.F x)).mul_const (A.G.f x)
    |>.const_mul ((-1/(x:ℂ))^4*A.w.S x)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by
        simp only [integrand,mono,atSum,E,F,G,U,plane,ofReal_sub]) |>.congr_deriv
  simp only [integrand,mono,atSum,E,F,G,U,plane,ofReal_sub,pow_succ]
  ring

private lemma bound (j : ℕ) (x a : ℝ) :
    ‖-I*A.integrand j a x‖ ≤ ‖A.integrand j 0 x‖ := by
  have h := A.sign
  rw [sq_eq_one_iff] at h
  rcases h with hs|hs <;>
    simp [integrand,mono,atSum,E,F,G,U,plane,Complex.norm_exp,hs]

theorem deriv_atSum (j : ℕ) (a : ℝ) :
    HasDerivAt (fun u => (A.atSum u).moment j) (-I*(A.atSum a).moment (j+1)) a := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A.integrand j) (F' := fun u x => -I*A.integrand (j+1) u x)
    (univ_mem : univ ∈ 𝓝 a)
    (Eventually.of_forall fun u => (A.integrable j u).aestronglyMeasurable_restrict_uIoc)
    (A.integrable j a)
    (((A.integrable (j+1) a).const_mul (-I)).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun x _ u _ => A.bound (j+1) x u)
    (A.integrable (j+1) 0).norm
    (Eventually.of_forall fun x _ u _ => A.derivative j x u)).2
  rw [intervalIntegral.integral_const_mul] at h
  exact h

/-- A contact integral and the surface terms, without any mixed moments. -/
def rhsODE : ℂ :=
  -I*(A.Q+p*q*A.forcing 2)+2*A.edge+p*q*A.edge₂

private lemma eliminate :
    let a := (p:ℂ)+q
    let b := a^2-r^2
    (2*a^2*z-b)*A.moment 2-I*a*b*A.moment 3 = A.rhsODE := by
  intro a b
  have g := A.test
  rw [A.polynomial.2,A.polynomial.1] at g
  have h := A.adjoint 1
  norm_num only [show (1+1:ℕ) = 2 by rfl,C₀,C₁,C₂,Nat.cast_ofNat] at h
  unfold rhsODE edge₂
  unfold b a dot at *
  linear_combination -2*g + (p:ℂ)*q*h

theorem energy_ode (a : ℝ) :
    let b := (a:ℂ)^2-r^2
    a*b*deriv (fun u => (A.atSum u).moment 2) a +
      (2*(a:ℂ)^2*z-b)*(A.atSum a).moment 2 = (A.atSum a).rhsODE := by
  intro b
  rw [(A.deriv_atSum 2 a).deriv,← (A.atSum a).eliminate,ofReal_sub,sub_add_cancel]
  unfold b
  ring

end Clock.Bulk.Sample
