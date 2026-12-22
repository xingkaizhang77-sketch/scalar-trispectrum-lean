module
public import Clock.Paper
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Equations (2.1)–(2.17). At a spacetime point the daggers can be
treated as independent variables, then specialized to complex conjugates. -/
open Complex Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Action

/-- Coordinate derivative in (2.3). Use j = −i for χ and j = i for χ†. -/
theorem rotate_deriv {φ h : ℝ → ℂ} {t : ℝ} {p d : ℂ}
    (hp : HasDerivAt φ p t) (hd : HasDerivAt h d t) (j Λ : ℂ) :
    HasDerivAt (fun u => exp (j / Λ * φ u) * h u)
      (exp (j / Λ * φ t) * (d + j / Λ * p * h t)) t := by
  convert (hp.const_mul (j / Λ)).cexp.mul hd using 1
  ring

abbrev Grad := Fin 4 → ℂ
def normSq (g p : Grad) := ∑ i, g i * (p i)^2

def original (g p d e : Grad) (h b V m c α Λ : ℂ) :=
  -normSq g p / 2 - V - m * h*b + α*(h+b) +
  ∑ i, g i * (-(e i)*(d i) - I/Λ*p i*(h*e i-b*d i) - c/Λ^2*(p i)^2*h*b)

/-- The only terms of (2.4) that depend jointly on the two fields. -/
def interaction (q h b z w c α Λ : ℂ) :=
  (1-c)/Λ^2*q*h*b + α*(z*h+w*b)

private lemma rotate_component (p d e h b c Λ z w : ℂ) (hw : z*w = 1) :
    -(w*(e + I/Λ*p*b)) * (z*(d + -I/Λ*p*h)) -
      I/Λ*p*(z*h*(w*(e + I/Λ*p*b))-w*b*(z*(d + -I/Λ*p*h))) -
      c/Λ^2*p^2*(z*h)*(w*b) = -e*d + (1-c)/Λ^2*p^2*h*b := by
  calc
    _ = (z*w) * (-e*d + (-I^2-c)/Λ^2*p^2*h*b) := by ring
    _ = _ := by rw [hw, I_sq]; ring

/-- (2.1) to (2.4) for any diagonal inverse metric, including FLRW.
m denotes the bare mass squared. -/
theorem rotate (g p d e : Grad) (φ h b V m c α Λ : ℂ) :
    let z := exp (-I/Λ*φ)
    let w := exp (I/Λ*φ)
    original g p (fun i => z*(d i + -I/Λ*p i*h)) (fun i => w*(e i + I/Λ*p i*b))
      (z*h) (w*b) V m c α Λ =
    -normSq g p / 2 - V - m*h*b - (∑ i, g i * e i * d i) +
      interaction (normSq g p) h b z w c α Λ := by
  intro z w
  have hw : z*w = 1 := by unfold z w; rw [← exp_add]; ring_nf; simp
  unfold original
  simp_rw [rotate_component _ _ _ _ _ _ _ _ _ hw]
  rw [show m*(z*h)*(w*b) = m*h*b by linear_combination m*h*b*hw]
  have eq : (∑ i, g i * (-e i * d i + (1-c)/Λ^2*(p i)^2*h*b)) =
      -(∑ i, g i * e i * d i) + (1-c)/Λ^2 * normSq g p * h*b := by
    simp only [normSq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq, interaction]
  ring

theorem effective_mass (m c l Λ : ℂ) (h : Λ ≠ 0) :
    -m + (1-c)/Λ^2 * (-(l*Λ)^2) = -(m+(1-c)*l^2) := by field_simp; ring

/-- X = ξ, U = ξ̇, Q = (∂ξ)². Scale the light and heavy fluctuations
independently by x and y. B and C are χ₀ and its conjugate, z,w the phases. -/
def perturbed (c α Λ l z w B C X U Q S T x y : ℂ) :=
  interaction (-(l*Λ)^2 - 2*l*Λ*x*U + x^2*Q) (w*B+y*S) (z*C+y*T)
    (z*exp (x*(-I*X/Λ))) (w*exp (x*(I*X/Λ))) c α Λ

def mixedPart (F : ℂ → ℂ → ℂ) (x : ℂ) := F x x - F x 0 - F 0 x + F 0 0

def mixing (c α Λ l z w B C X U S T : ℂ) :=
  z/Λ*(-2*(1-c)*l*C*U-I*α*X)*S + w/Λ*(-2*(1-c)*l*B*U+I*α*X)*T

def cubic (c α Λ l z w B C X U Q S T : ℂ) :=
  z/Λ^2*((1-c)*C*Q-α/2*X^2)*S + w/Λ^2*((1-c)*B*Q-α/2*X^2)*T -
    2*(1-c)*l/Λ*U*T*S

def quartic (c α Λ z w X Q S T : ℂ) :=
  I*α/(6*Λ^3)*z*X^3*S - I*α/(6*Λ^3)*w*X^3*T + (1-c)/Λ^2*Q*T*S

private def tail (p x : ℂ) :=
  x * (exp (x*p) - ∑ i ∈ Finset.range 4, (x*p)^i / (i.factorial : ℂ))

private lemma tail_bound (p : ℂ) : tail p =O[𝓝 0] fun x : ℂ => x^5 := by
  have hp : Filter.Tendsto (fun x : ℂ => x*p) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℂ => x*p) by fun_prop).tendsto 0
  have h := (Complex.exp_sub_sum_range_isBigO_pow 4).comp_tendsto hp
  have h' := (isBigO_refl (fun x : ℂ => x^4) (𝓝 0)).const_mul_left (p^4)
  exact ((isBigO_refl (fun x : ℂ => x) (𝓝 0)).mul (h.trans
    (h'.congr (fun x => by simp [mul_pow, mul_comm]) (fun _ => rfl)))).congr
      (fun _ => rfl) (fun x => by ring)

set_option maxHeartbeats 3000000 in
/-- Mixed part of (2.4) after (2.5), with a pointwise fifth-order remainder.
No expansion in λ or μ is made here. -/
theorem vertices (c α Λ l z w B C X U Q S T : ℂ) :
    (fun x => mixedPart (perturbed c α Λ l z w B C X U Q S T) x -
      (x^2 * mixing c α Λ l z w B C X U S T +
       x^3 * cubic c α Λ l z w B C X U Q S T +
       x^4 * quartic c α Λ z w X Q S T)) =O[𝓝 0] fun x : ℂ => x^5 := by
  refine (((tail_bound (-I*X/Λ)).const_mul_left (α*z*S)).add
    ((tail_bound (I*X/Λ)).const_mul_left (α*w*T))).congr ?_ (fun _ => rfl)
  intro x
  norm_num [mixedPart, perturbed, interaction, mixing, cubic, quartic, tail,
    Finset.sum_range_succ, Nat.factorial]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  generalize hr : Λ⁻¹ = r
  have er : Λ*r^2 = r := by
    by_cases h : Λ = 0
    · simp [← hr, h]
    rw [← hr, sq, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  ring_nf
  simp [I_sq, I_pow_three]
  linear_combination 2*(1-c)*l*U*x^2*(z*S*C+w*T*B+x*T*S)*er

/-- At order α² two vertices have one heavy leg each. At tree level
all internal lines must then be heavy. m,p,q count single-heavy vertices
of degree 2,3,4 and u,v count double-heavy vertices of degree 3,4.
i,j count internal light and heavy lines. -/
def budget (n m p q u v i j : ℕ) : Prop :=
  m+p+q = 2 ∧ m+p+q+u+v = i+j+1 ∧ m+p+q+2*(u+v) = 2*j ∧
    m+2*p+3*q+u+2*v = n+2*i

set_option maxHeartbeats 1000000 in
theorem four_point (m p q u v i j : ℕ) :
    budget 4 m p q u v i j ↔ i = 0 ∧ j = 1+u+v ∧
      ((m=0 ∧ p=2 ∧ q=0 ∧ u=0 ∧ v=0) ∨
       (m=1 ∧ p=1 ∧ q=0 ∧ u=1 ∧ v=0) ∨
       (m=2 ∧ p=0 ∧ q=0 ∧ u=2 ∧ v=0) ∨
       (m=1 ∧ p=0 ∧ q=1 ∧ u=0 ∧ v=0) ∨
       (m=2 ∧ p=0 ∧ q=0 ∧ u=0 ∧ v=1)) := by
  unfold budget
  constructor
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    by_cases hq : q = 1
    · right; right; right; left; exact ⟨by omega, by omega, hq, by omega, by omega⟩
    by_cases hv : v = 1
    · right; right; right; right; exact ⟨by omega, by omega, by omega, by omega, hv⟩
    by_cases hu : u = 0
    · left; exact ⟨by omega, by omega, by omega, hu, by omega⟩
    by_cases hu' : u = 1
    · right; left; exact ⟨by omega, by omega, by omega, hu', by omega⟩
    right; right; left; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hi,hj,h⟩
    rcases h with h|h|h|h|h <;> omega

theorem three_point (m p q u v i j : ℕ) :
    budget 3 m p q u v i j ↔ i = 0 ∧ j = 1+u+v ∧
      ((m=1 ∧ p=1 ∧ q=0 ∧ u=0 ∧ v=0) ∨
       (m=2 ∧ p=0 ∧ q=0 ∧ u=1 ∧ v=0)) := by
  unfold budget
  constructor
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    by_cases hu : u = 0
    · left; omega
    right; omega
  · rintro ⟨hi,hj,h⟩
    rcases h with h|h <;> omega

/-- A higher Taylor term in the exponential has one heavy field and at
least four light fields. If r such vertices carry a total of k light legs,
the tree and α² conditions exclude all of them for n ≤ 4 external legs. -/
theorem no_higher {n m p q u v r k i j : ℕ} (hn : n ≤ 4)
    (hα : m+p+q+r = 2) (ht : m+p+q+r+u+v = i+j+1)
    (hh : m+p+q+r+2*(u+v) = 2*j) (hl : m+2*p+3*q+k+u+2*v = n+2*i)
    (hk : 4*r ≤ k) (hempty : r = 0 → k = 0) :
    r = 0 ∧ budget n m p q u v i j := by
  have hr : r = 0 := by omega
  have hzero := hempty hr
  unfold budget
  omega

/-- Scaling the linear source also scales the driven field. -/
theorem scale_background (s α l m : ℝ) :
    Clock.χ (s*α) l m = s * Clock.χ α l m := by
  simp [Clock.χ, mul_div_assoc]

/-- Scale the source and the driven background together. Each power of
the rescaling parameter tags one heavy endpoint. -/
theorem scale_vertices (s c α Λ l z w B C X U Q S T : ℂ) :
    mixing c (s*α) Λ l z w (s*B) (s*C) X U S T =
      s * mixing c α Λ l z w B C X U S T ∧
    cubic c (s*α) Λ l z w (s*B) (s*C) X U Q S T =
      s * cubic c α Λ l z w B C X U Q S T +
      (1-s) * (-2*(1-c)*l/Λ*U*T*S) ∧
    quartic c (s*α) Λ z w X Q S T = s * quartic c α Λ z w X Q S T +
      (1-s) * ((1-c)/Λ^2*Q*T*S) := by
  unfold mixing cubic quartic
  refine ⟨?_, ?_, ?_⟩ <;> ring

end MWZ.Action
