module
public import Clock.Leading
/-! H=1, φ̇₀=λΛ, Pζ(k)=1/(2φ̇₀²k³). Strip the oscillatory cosine and,
for soft modes, P^(−3/2) or p^(−3/2) throughout. -/
open Real
@[expose] public noncomputable section
namespace Clock

def shape4 (v prodK kT T : ℝ) :=
  (T/v^4)/((2*π)^6*(1/(4*π^2*v^2))^3*(kT/4)^3/prodK^3)
def power (v k : ℝ) := 1/(2*v^2*k^3)
def shape3 (v k q Bξ : ℝ) :=
  5/12*(-Bξ/v^3)/(power v k*power v q)
def fOsc (l α Λ a : ℝ) := 5/(3*√2)*l*(α/Λ)^2*a

/-- In the collapsed limit k₁₂=K, k₃₄=KR and prodK=k₁k₂k₃k₄. -/
lemma collapsedShape (l m α Λ K R prodK d : ℝ) (hl : 0 < l) (hm : 0 < m)
    (hΛ : 0 < Λ) (hk : 0 < K) (hr : 0 < R) (hprod : 0 < prodK) :
    shape4 (l*Λ) prodK (K+K*R)
      (π*α^2/(128*m*Λ^4)*(√(K*(K*R)))^3/prodK^3*
        graphs (direct d l m) (mixed d l m)) =
    π*l^2/(16*m)*(α/Λ)^2*graphs (direct d l m) (mixed d l m)* (8*(√R)^3/(1+R)^3) := by
  unfold shape4
  rw [← mul_assoc K,← pow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le,
    show K+K*R = K*(1+R) by ring]
  field_simp
  ring

def eqBracket (d l m : ℝ) :=
  1-d*l*(3*l+5*m)/(m*(l+m*3))+8*d^2*l^3/(m*(l+m)*(l+m*3))

/-- k₁=k₂=k₃=k, k₄=q. At leading soft order kT=3k. -/
lemma softShape (l m α Λ k q d : ℝ) (hl : m < l) (hm : 0 < m)
    (hΛ : 0 < Λ) (hk : 0 < k) (hq : 0 < q) :
    |shape4 (l*Λ) (k^3*q) (3*k)
      (π*α^2/(4*Λ^4*k^6*q^3)*√(l/m)/(l+m)*softWeights d l m (1/3) (1/3) (1/3))| =
    16*π*(1-d)^2*l^2/(27*(l+m))*(α/Λ)^2*√(l/m)*|eqBracket d l m| := by
  have hp := hm.trans hl
  rw [equilateral d hl hm]
  let F := 16*π*(1-d)^2*l^2/(27*(l+m))*(α/Λ)^2*√(l/m)
  have hf : 0 ≤ F := by unfold F; positivity
  change _ = F*|eqBracket d l m|
  rw [← abs_of_nonneg hf, ← abs_mul]
  congr 1
  unfold shape4 eqBracket F
  field_simp
  ring

/-- k₁=k₂=k, k₃=q. The factor 2√2 converts p^(−3/2) to (p/2)^(−3/2). -/
lemma squeezedShape (l α Λ k q a : ℝ) (hl : 0 < l) (hΛ : 0 < Λ)
    (hk : 0 < k) (hq : 0 < q) :
    shape3 (l*Λ) k q (α^2*(2*k)^3/(2*Λ^3*(k*k*q)^3)*a) =
      -2*fOsc l α Λ a*(2*√2) := by
  unfold shape3 power fOsc
  field_simp
  ring
end Clock
