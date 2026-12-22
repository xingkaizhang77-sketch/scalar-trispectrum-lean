module
public import Clock.Triangle
/-! Test the *bare* heavy equation on two light legs. Units k₁₂₃=1.
x is signed by the SK branch. The three moments keep the full mixed
propagator and strip just the two elementary light polynomials. -/
open Complex MeasureTheory
@[expose] public noncomputable section
namespace Clock.Bulk

def dot (p q r : ℝ) : ℂ := ((r:ℂ)^2-p^2-q^2)/2
def plane (p : ℝ) (s N : ℂ) : Wave := fun x => N*exp (-I*p*s*x)
lemma plane_deriv (p : ℝ) (s N : ℂ) (x : ℝ) :
    HasDerivAt (plane p s N) (-I*p*s*plane p s N x) x := by
  apply (((dreal x).const_mul (-I*p*s)).cexp.const_mul N).congr_deriv
  unfold plane
  ring

/-- Either SK value of a free external leg, with arbitrary normalization. -/
def light (p : ℝ) (s N : ℂ) (hs : s^2=1) : Leg where
  k := p
  f x := (1+I*p*(s*x))*plane p s N x
  v x := (p:ℂ)^2*x*plane p s N x
  free := by
    constructor
    · intro x _
      apply ((((dreal x).const_mul s).const_mul (I*p)).const_add 1 |>.mul
        (plane_deriv p s N x)).congr_deriv
      ring_nf
      rw [I_sq,hs]
      ring
    · intro x hx
      apply (((dreal x).const_mul ((p:ℂ)^2)).mul (plane_deriv p s N x)).congr_deriv
      have hn := ofReal_ne_zero.mpr hx.ne
      simp only [InIn.potential]
      field_simp
      ring

structure Sample (z t : ℂ) (p q r : ℝ) where
  w : Window z t
  A : Kernel (↑r) z
  s : ℂ
  sign : s^2 = 1
  i : ℂ
  j : ℂ
  k : ℂ

namespace Sample
variable {z t : ℂ} {p q r : ℝ} (a : Sample z t p q r)
def U := light r a.s a.i a.sign
def V := light p a.s a.j a.sign
def W := light q a.s a.k a.sign
def E := plane p a.s a.j
def F := plane q a.s a.k
lemma ce : Reg a.E := fun x _ => (plane_deriv p a.s a.j x).continuousAt.continuousWithinAt
lemma cf : Reg a.F := fun x _ => (plane_deriv q a.s a.k x).continuousAt.continuousWithinAt
lemma lv (x : ℝ) : a.V.f x = (1+I*p*(a.s*x))*a.E x := rfl
lemma lw (x : ℝ) : a.W.f x = (1+I*q*(a.s*x))*a.F x := rfl
lemma dv (x : ℝ) : vel a.V.v x = -(p*(a.s*x))^2*a.E x := by
  simp only [vel,V,light,E,mul_pow,a.sign];ring
lemma dw (x : ℝ) : vel a.W.v x = -(q*(a.s*x))^2*a.F x := by
  simp only [vel,W,light,F,mul_pow,a.sign];ring
def G := bare a.w a.U a.A
def Q := a.w.avg (a.U.f*a.V.f*a.W.f)
def Y := bareSlope a.w a.U a.V a.W a.A
def J := a.w.mass (cross a.V a.W (dot p q r)*a.G.f)
def edge := a.w.edge (flux z a.w.S (a.V.f*a.W.f) (dp a.V a.W) a.G.f a.G.v)/2
def mono (j : ℕ) : Wave := fun x => (a.s*x)^j*a.E x*a.F x*a.G.f x
def moment (j : ℕ) := a.w.mass (a.mono j)
lemma regular (j : ℕ) : Reg (a.mono j) :=
  (((((continuousOn_const.mul continuous_ofReal.continuousOn).pow j).mul a.ce).mul a.cf).mul
    a.G.cont)

lemma test : a.J + a.edge = I/2*a.Q-z*a.Y := by
  have hk : a.U.k^2 = a.V.k^2+a.W.k^2+2*dot p q r := by
    simp only [U,V,W,light,dot];ring
  have e := joint_eq a.w a.V a.W (dot p q r) a.G hk
  have h : a.V.f*a.W.f*charge a.w a.U = (-I) • (a.w.P*(a.U.f*a.V.f*a.W.f)) := by
    ext x : 1
    simp only [charge,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hj : a.J+a.edge = joint a.w a.V a.W (dot p q r) a.G := by
    unfold J edge joint
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [rhs,Pi.mul_apply]
    ring
  rw [hj,e,h,mass_scale,mass_phase]
  change split z (-I*a.Q) a.Y = _
  unfold split
  ring

lemma polynomial :
    a.Y = (-((p:ℂ)^2+q^2))*a.moment 2+(-I*p*q*(p+q))*a.moment 3 ∧
    a.J = (-dot p q r)*a.moment 2 + (-I*dot p q r*(p+q))*a.moment 3 +
      ((dot p q r-p*q)*p*q)*a.moment 4 := by
  unfold moment
  constructor
  · rw [← mass_scale,← mass_scale,← mass_add a.w ((a.regular 2).const_smul _)
      ((a.regular 3).const_smul _)]
    apply intervalIntegral.integral_congr
    intro x _
    have e : vel (dp a.V a.W) x =
        vel a.V.v x * a.W.f x + a.V.f x * vel a.W.v x := by
      unfold vel dp InIn.dprod;ring
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mono,e,a.lv x,
      a.lw x,a.dv x,a.dw x,G]
    ring
  · rw [← mass_scale,← mass_scale,← mass_scale,← mass_add a.w ((a.regular 2).const_smul _)
      ((a.regular 3).const_smul _),← mass_add a.w
      (((a.regular 2).const_smul _).add ((a.regular 3).const_smul _)) ((a.regular 4).const_smul _)]
    apply intervalIntegral.integral_congr
    intro x _
    have e : cross a.V a.W (dot p q r) x =
        -vel a.V.v x*vel a.W.v x - (a.s*x)^2*dot p q r*a.V.f x*a.W.f x := by
      unfold vel cross InIn.contraction
      rw [mul_pow,a.sign]; ring
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mono,e,a.lv x,
      a.lw x,a.dv x,a.dw x]
    linear_combination (-(-1/(x:ℂ))^4*a.w.S x*a.G.f x*dot p q r*p*q*(a.s*x)^4*
      a.E x*a.F x)*I_sq
end Sample

/-- A common linear extraction (branch sum and finite part) applied to every
integral for this routing. It is specified only on the tested observables. -/
abbrev Extract (z t : ℂ) (p q r : ℝ) := (Sample z t p q r → ℂ) →ₗ[ℂ] ℂ

lemma finite_test {z t : ℂ} {p q r : ℝ} (L : Extract z t p q r) :
    L Sample.J + L Sample.edge = I/2*L Sample.Q-z*L Sample.Y ∧
    L Sample.Y = (-((p:ℂ)^2+q^2))*L (fun a => a.moment 2)+
      (-I*p*q*(p+q))*L (fun a => a.moment 3) ∧
    L Sample.J = (-dot p q r)*L (fun a => a.moment 2)+
      (-I*dot p q r*(p+q))*L (fun a => a.moment 3)+
      ((dot p q r-p*q)*p*q)*L (fun a => a.moment 4) := by
  have h₁ := congrArg L (show Sample.J+Sample.edge =
    (I/2) • Sample.Q - z • Sample.Y from funext Sample.test)
  have h₂ := congrArg L (show Sample.Y =
    (-((p:ℂ)^2+q^2)) • (fun a => a.moment 2) +
    (-I*p*q*(p+q)) • (fun a => a.moment 3) from funext fun a => a.polynomial.1)
  have h₃ := congrArg L (show Sample.J =
    (-dot p q r) • (fun a => a.moment 2) +
    (-I*dot p q r*(p+q)) • (fun a => a.moment 3) +
    ((dot p q r-p*q)*p*q) • (fun a => a.moment 4) from funext fun a => a.polynomial.2)
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma projected_test {z t : ℂ} {p q r : ℝ} (L : Extract z t p q r) (e : L Sample.edge = 0) :
    L Sample.J = I/2*L Sample.Q-z*L Sample.Y ∧
    L Sample.Y = (-((p:ℂ)^2+q^2))*L (fun a => a.moment 2)+
      (-I*p*q*(p+q))*L (fun a => a.moment 3) ∧
    L Sample.J = (-dot p q r)*L (fun a => a.moment 2)+
      (-I*dot p q r*(p+q))*L (fun a => a.moment 3)+
      ((dot p q r-p*q)*p*q)*L (fun a => a.moment 4) := by
  simpa only [e,add_zero] using finite_test L
end Clock.Bulk
