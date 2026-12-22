module
public import Clock.Base

/-! Sections 2 and 4, Appendices A–C. y=±μ, z=Δ±, t=iλ, d=1-c.
The algebra uses t²=-λ². Keeping the two linear factors of the conjugated
background denominator visible avoids divisions by c. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock

def χ (α l m : ℝ) : ℂ := α / ((m:ℂ)^2+9/4-l^2+3*ix l)
def driven (α l m : ℝ) : Wave := fun u => Complex.exp (ix l*u) * χ α l m
lemma phase_sq (l : ℝ) : ix l ^ 2 = -(l:ℂ)^2 := by
  simp [ix, mul_pow, I_sq]

lemma bg_ne (l m : ℝ) : (m:ℂ)^2+9/4-l^2+3*ix l ≠ 0 := by
  intro e
  have hi := congrArg im e
  have hr := congrArg re e
  simp [ix, ← ofReal_pow] at hi hr
  nlinarith [sq_nonneg m]

/-- A driven solution of (2.7), with actual time derivatives. -/
lemma background (α l m : ℝ) (u : ℝ) :
    ∃ v : Wave, HasDerivAt (driven α l m) (v u) u ∧
      HasDerivAt v ((α:ℂ)*Complex.exp (ix l*u) - 3*v u -
      ((m:ℂ)^2+9/4)*driven α l m u) u := by
  have h : HasDerivAt (driven α l m) (ix l * driven α l m u) u := by
    apply (((dreal u).const_mul (ix l)).cexp.mul_const (χ α l m)).congr_deriv
    unfold driven
    ring
  refine ⟨fun x => ix l * driven α l m x, h, ?_⟩
  apply (h.const_mul (ix l)).congr_deriv
  rw [← mul_assoc, ← pow_two, phase_sq]
  have eq : ((m:ℂ)^2+9/4-l^2+3*ix l) * χ α l m = α := by
    unfold χ
    exact mul_div_cancel₀ _ (bg_ne l m)
  unfold driven
  linear_combination Complex.exp (ix l*u) * eq

/-- Raw C_derivative, M_xi and M_dot from A.21 respectively. -/
def C (d t z h : ℂ) := -d*h*((z+t)*(3-z-t))
def M (d t z : ℂ) := 2*d*t/z
def N (d t z h : ℂ) := 2*d^2*t^2*h*(3-z-t)/z
def V (d t z : ℂ) := (1-d)*(1-2*d*t^2/(z*(z-t)))
def vertex (d t z h : ℂ) := 1 + C d t z h + M d t z + N d t z h

lemma dictionary (α l m y : ℝ) (ha : α ≠ 0) (hy : y^2 = m^2) :
    let z := Δ y
    let t := ix l
    z ≠ 0 ∧ z-t ≠ 0 ∧
    ((conj (χ α l m) / α) * (3-z-t)) * (z-t) = 1 ∧
    (z+t)*(3-z-t) = (↑(l+y):ℂ)^2+9/4 := by
  have hz : Δ y - ix l ≠ 0 := by
    intro e
    have := congrArg re e
    norm_num [Δ,ix] at this
  have he : (y:ℂ)^2=(m:ℂ)^2 := by exact_mod_cast hy
  have hden : (3-Δ y-ix l)*(Δ y-ix l) = conj ((m:ℂ)^2+9/4-l^2+3*ix l) := by
    simp only [map_add, map_div₀, map_sub, map_pow, map_mul, conj_ofReal, map_ofNat, ix, Δ, conj_I]
    ring_nf
    rw [I_sq, he]
    ring
  refine ⟨delta_ne y,hz,?_,?_⟩
  · unfold χ
    rw [mul_assoc, hden, map_div₀, conj_ofReal]
    have hn := (map_ne_zero (starRingEnd ℂ)).mpr (bg_ne l m)
    generalize conj ((m:ℂ)^2+9/4-l^2+3*ix l) = b at hn ⊢
    have ha' := ofReal_ne_zero.mpr ha
    field_simp
  · simp only [Δ, ix, ofReal_add]
    ring_nf
    rw [I_sq]
    ring

variable {t z h : ℂ}
lemma raw_factors (d : ℂ) (hz : z ≠ 0) (ht : z-t ≠ 0)
    (hh : h*(3-z-t)*(z-t) = 1) :
    C d t z h = -d*(z+t)/(z-t) ∧ N d t z h = 2*d^2*t^2/(z*(z-t)) := by
  have h' : h*(3-z-t) = 1/(z-t) := (eq_div_iff ht).mpr hh
  unfold C N
  constructor
  · linear_combination -d*(z+t)*h'
  · have eq : 2*d^2*t^2*h*(3-z-t) = 2*d^2*t^2/(z-t) := by linear_combination 2*d^2*t^2*h'
    rw [eq]
    field_simp [hz,ht]

lemma vertex_eq (d : ℂ) (hz : z ≠ 0) (ht : z-t ≠ 0)
    (hh : h*(3-z-t)*(z-t) = 1) : vertex d t z h = V d t z := by
  obtain ⟨hc,hn⟩ := raw_factors d hz ht hh
  unfold vertex V M
  rw [hc,hn]
  field_simp
  ring

/-- B.7, B.11, B.13, B.16 with g, Q and the unreduced hard integral H arbitrary. -/
def softGraphs (d t z h g Q H : ℂ) :=
  let c := 1-d
  let a := c*g*Q
  let b := M d t z/2*(3+C d t z h)*a
  let e := d*(3*c+C d t z h)*a-c^2*d*g*z*H
  let k := 2*d*N d t z h*a+c^2*d^2*t^2/z*g*H
  a+b+e+k

def softResult (d t z g Q H : ℂ) :=
  (1-d)^2*g*(Q+d*((4+3*t/z)*Q-z*H)+d^2*(-4*t^2/(z*(z-t))*Q+t^2/z*H))

lemma soft_exact (d g Q H : ℂ) (hz : z ≠ 0) (ht : z-t ≠ 0)
    (hh : h*(3-z-t)*(z-t) = 1) :
    softGraphs d t z h g Q H = softResult d t z g Q H := by
  obtain ⟨hc,hn⟩ := raw_factors d hz ht hh
  simp only [softGraphs, softResult, hc, hn, M]
  field_simp
  ring

/-- C.2 + C.4, retaining the common soft integral and hard SK factor. -/
lemma squeezed (d g K : ℂ) (hz : z ≠ 0) (ht : z-t ≠ 0)
    (hh : h*(3-z-t)*(z-t) = 1) :
    (1-d)*g*(1+C d t z h)*K+(1-d)*g*(M d t z+N d t z h)*K =
      (1-d)*g*V d t z*K := by
  rw [← vertex_eq d hz ht hh]
  unfold vertex
  ring

end Clock
