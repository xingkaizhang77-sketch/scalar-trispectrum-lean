module
public import Clock.Waveforms

/-! Projected hard integrals before collecting the exponentials.
For the positive and negative contour branches j = ±i. Light fields
and their time derivatives are evaluated at (1 − ε j)η. Differentiation
acts on the original mode before the shift of its argument. The powers
in the measure, the projected soft leg and the metric use real η. -/
open Complex Set
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- External mode with its momentum normalization removed. -/
def legField (j q : ℂ) (τ : ℂ) := (1-j*q*τ)*exp (j*q*τ)

lemma legField_derivative (j q : ℂ) (hj : j^2 = -1) (τ : ℂ) :
    HasDerivAt (legField j q) (q^2*τ*exp (j*q*τ)) τ := by
  have d := (hasDerivAt_id' τ).const_mul (j*q)
  apply ((d.const_sub 1).mul d.cexp).congr_deriv
  ring_nf
  rw [hj]
  ring

/-- At real time these are the field and velocity of the free external
leg used by the ordered propagators. Its SK sign is s = −j/i. -/
theorem legField_external (q : ℝ) (s : ℂ) (hs : s^2 = 1) (t : ℝ) :
    let j := -I*s
    (Bulk.external q s hs).f t = Bulk.extNorm q * legField j q t ∧
    (Bulk.external q s hs).v t = Bulk.extNorm q * deriv (legField j q) (t:ℂ) := by
  intro j
  have hj : j^2 = -1 := by rw [show j = -I*s by rfl,mul_pow,neg_sq,I_sq,hs,mul_one]
  rw [(legField_derivative _ _ hj _).deriv]
  simp only [Bulk.external,Bulk.light,Bulk.plane,legField,j]
  rw [show -I*(q:ℂ)*s = -I*s*q by ring]
  constructor <;> ring

def legTime (j : ℂ) (e t : ℝ) : ℂ := (1-e*j)*t

def fieldAt (j q : ℂ) (e : ℝ) : Wave := fun t =>
  legField j q (legTime j e t)

def velocityAt (j q : ℂ) (e : ℝ) : Wave := fun t =>
  deriv (legField j q) (legTime j e t)

private lemma phase_time {j : ℂ} (hj : j^2 = -1) (q : ℂ) (e t : ℝ) :
    j*q*legTime j e t = q*(tilt j e*t) := by
  unfold tilt legTime
  ring_nf
  rw [hj]
  ring

private lemma fieldAt_eq {j : ℂ} (hj : j^2 = -1) (q : ℂ) (e t : ℝ) :
    fieldAt j q e t = (1-q*(tilt j e*t))*exp (q*(tilt j e*t)) := by
  rw [fieldAt,legField,phase_time hj]

private lemma velocityAt_eq {j : ℂ} (hj : j^2 = -1) (q : ℂ) (e t : ℝ) :
    velocityAt j q e t = q^2*legTime j e t*exp (q*(tilt j e*t)) := by
  rw [velocityAt,(legField_derivative _ _ hj _).deriv,phase_time hj]

/-- Pair contraction for equal, back-to-back hard legs, with the hard
momentum sum set to one. The spatial dot product is −(1/2)². -/
def pairLegs (p : End) (j : ℂ) (e : ℝ) : Wave := fun t =>
  let K := fieldAt j (1/2) e
  let D := velocityAt j (1/2) e
  p.u * (K t*K t) + p.v * contraction (-(1/2)^2) K K D D t

def triangleLegs (r t u j : ℂ) (e : ℝ) : Wave := fun η =>
  fieldAt j r e η * fieldAt j t e η * fieldAt j u e η

lemma triangleLegs_eq (r t u j : ℂ) (hs : r+t+u=1) (hj : j^2 = -1) (e η : ℝ) :
    triangleLegs r t u j e η =
      exp (tilt j e*η) * three r t u (tilt j e*(-η)) := by
  have a (x : ℂ) : r*x+t*x+u*x = x := by rw [← add_mul,← add_mul,hs,one_mul]
  simp only [triangleLegs,fieldAt_eq hj]
  rw [mul_mul_mul_comm (1-_) (exp _) (1-_) (exp _),← exp_add,
    mul_mul_mul_comm _ (exp _) (1-_) (exp _),← exp_add,a]
  unfold three
  ring

lemma pairLegs_eq (p : End) (j : ℂ) (hj : j^2 = -1) (e η : ℝ) :
    let z := tilt j e
    let y := -(η:ℂ)
    pairLegs p j e η = exp (z*η) *
      (p.u * leg (z*y) + p.v * (y^2/4*(1+z*y+(z*y)^2/2))) := by
  have h (x : ℂ) : exp (1/2*x) * exp (1/2*x) = exp x := by
    rw [← exp_add,show 1/2*x+1/2*x=x by ring]
  have τ : legTime j e η = -j*(tilt j e*η) := by
    unfold legTime tilt
    ring_nf
    rw [hj]
    ring
  simp only [pairLegs,contraction,fieldAt_eq hj,velocityAt_eq hj,τ,leg]
  rw [← h (tilt j e*η)]
  ring_nf
  rw [hj]
  ring

/-- Finite part on the original negative-time interval. The coefficient
of the subtraction is the value of the full leg contraction at zero. -/
def timeWithLegs (P l m : ℝ) (F : Wave) (a : ℝ) :=
  let k := 1/P
  (∫ η in -a⁻¹..-a, timeDensity k l (-m) η * F η) +
    F 0 * (softAt k l (-m) (-1) / (k:ℂ)^3) * ((a:ℂ)^s (l-m) / s (l-m))

theorem timeWithLegs_eq (P l m : ℝ) (z : ℂ) (f : ℂ → ℂ) (F : Wave) (a : ℝ)
    (hF : ∀ η : ℝ, F η = exp (z*η) * f (-η)) :
    timeWithLegs P l m F a = timeEnd P l (-m) z f a := by
  simp only [timeWithLegs,timeEnd,hF,ofReal_zero,mul_zero,exp_zero,neg_zero,one_mul,
    sub_eq_add_neg,mul_assoc]

def pairTime (P l m : ℝ) (p : End) (j : ℂ) : Reg := fun e a =>
  timeWithLegs P l m (pairLegs p j e) a

def triangleTime (P l m : ℝ) (r t u j : ℂ) : Reg := fun e a =>
  timeWithLegs P l m (triangleLegs r t u j e) a

def quarticTime (P l m : ℝ) (r t u : ℂ) : Reg := fun e a =>
  (triangleTime P l m r t u (-I) e a - triangleTime P l m r t u I e a) /
    ((P*r)*(P*t)*(P*u))

theorem pairTime_eq (P l m : ℝ) (p : End) (j : ℂ) (hj : j^2 = -1) :
    pairTime P l m p j = pairAt P l m p j := by
  funext e a
  unfold pairTime pairAt
  exact timeWithLegs_eq _ _ _ _ _ _ _ (pairLegs_eq p j hj e)

theorem triangleTime_eq (P l m : ℝ) (r t u j : ℂ) (hs : r+t+u=1) (hj : j^2 = -1) :
    triangleTime P l m r t u j = triangleAt P l m r t u j := by
  funext e a
  unfold triangleTime triangleAt
  exact timeWithLegs_eq _ _ _ _ _ _ _ (triangleLegs_eq r t u j hs hj e)

theorem quarticTime_eq (P l m : ℝ) (r t u : ℂ) (hs : r+t+u=1) :
    quarticTime P l m r t u = quarticAt P l m r t u := by
  funext e a
  simp only [quarticTime,quarticAt,triangleTime_eq P l m r t u I hs I_sq,
    triangleTime_eq P l m r t u (-I) hs (by rw [neg_sq,I_sq])]

end Clock.Paper
