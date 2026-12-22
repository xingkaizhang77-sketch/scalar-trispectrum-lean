module
public import MWZ.Action
public import MWZ.Modes

/-! Put the rolling background and both fluctuations into (2.1). -/
open Complex Asymptotics Clock
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Action

def z (l t : ℝ) := exp (-ix l * t)
lemma conformal (l η : ℝ) : z l (-Real.log (-η)) = Modes.osc l (-η) := by
  simp [z, Modes.osc, ix]; ring_nf

lemma dagger_phase (l t : ℝ) : conj (z l t) = exp (ix l * t) := by
  simp [z, ix, ← exp_conj]

def roll (Λ l x : ℂ) (r : Grad) : Grad :=
  fun i => (if i = 0 then l*Λ else 0) + x*r i

lemma roll_sq (Λ l x : ℂ) (g r : Grad) (hg : g 0 = -1) :
    normSq g (roll Λ l x r) = -(l*Λ)^2 - 2*l*Λ*x*r 0 + x^2*normSq g r := by
  simp [normSq, roll, Fin.sum_univ_succ, hg]
  ring

/-- The original density with the complete field redefinition, including
the inflaton fluctuation. V may depend arbitrarily on x, and d,e are the
gradients of the rotated heavy fields, depending only on y. -/
def density (α l m t : ℝ) (Λ c bare X S T : ℂ) (g r : Grad)
    (V : ℂ → ℂ) (d e : ℂ → Grad) (x y : ℂ) :=
  let φ := Λ*l*t+x*X
  let p := roll Λ l x r
  let H := driven α l m t + y*S
  let J := conj (driven α l m t) + y*T
  let Z := exp (-I/Λ*φ)
  let W := exp (I/Λ*φ)
  original g p (fun i => Z*(d y i + -I/Λ*p i*H)) (fun i => W*(e y i + I/Λ*p i*J))
    (Z*H) (W*J) (V x) bare c α Λ

private theorem separate (α l m t : ℝ) (Λ c bare X S T : ℂ) (g r : Grad)
    (V : ℂ → ℂ) (d e : ℂ → Grad) (hg : g 0 = -1) (hΛ : Λ ≠ 0) :
    mixedPart (density α l m t Λ c bare X S T g r V d e) =
    mixedPart (perturbed c α Λ l (z l t) (conj (z l t)) (χ α l m) (conj (χ α l m))
      X (r 0) (normSq g r) S T) := by
  let L := fun x => -normSq g (roll Λ l x r) / 2 - V x
  let R := fun y => -bare*(driven α l m t+y*S)*(conj (driven α l m t)+y*T) -
    ∑ i, g i * e y i * d y i
  have eq (x y : ℂ) : density α l m t Λ c bare X S T g r V d e x y =
      L x + R y + perturbed c α Λ l (z l t) (conj (z l t)) (χ α l m) (conj (χ α l m))
        X (r 0) (normSq g r) S T x y := by
    have hz : exp (-I/Λ*(Λ*l*t+x*X)) = z l t * exp (x*(-I*X/Λ)) := by
      rw [z, ← exp_add, ix]; congr 1; field_simp; ring
    have hw : exp (I/Λ*(Λ*l*t+x*X)) = conj (z l t) * exp (x*(I*X/Λ)) := by
      rw [dagger_phase, ← exp_add, ix]; congr 1; field_simp
    have hb : driven α l m t = conj (z l t) * χ α l m := by rw [dagger_phase]; rfl
    unfold density
    dsimp only
    rw [rotate]
    simp only [L, R, hb, map_mul, starRingEnd_self_apply, hz, hw, roll_sq _ _ _ _ _ hg,
      perturbed]
    ring
  funext x
  simp only [mixedPart, eq]
  ring

/-- (2.1) evaluated on (2.3), (2.5), (2.8) implies all mixed terms
(2.15)–(2.17). The pure light and pure heavy pieces cancel identically. -/
theorem from_original (α l m t : ℝ) (Λ c bare X S T : ℂ) (g r : Grad)
    (V : ℂ → ℂ) (d e : ℂ → Grad) (hg : g 0 = -1) (hΛ : Λ ≠ 0) :
    let Z := z l t
    let B := χ α l m
    let Q := normSq g r
    (fun x => mixedPart (density α l m t Λ c bare X S T g r V d e) x -
      (x^2 * mixing c α Λ l Z (conj Z) B (conj B) X (r 0) S T +
       x^3 * cubic c α Λ l Z (conj Z) B (conj B) X (r 0) Q S T +
       x^4 * quartic c α Λ Z (conj Z) X Q S T)) =O[𝓝 0] fun x : ℂ => x^5 := by
  dsimp only
  rw [separate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hΛ]
  exact vertices ..

/-- Homogeneous heavy part of (2.4), including the comoving volume.
Vary the conjugate coordinate J and its velocity E independently. -/
def homogeneous (α l t : ℝ) (Λ c bare H J D E : ℂ) :=
  exp (3*(t:ℂ)) * (E*D - bare*H*J +
    interaction (-((l:ℂ)*Λ)^2) H J (z l t) (conj (z l t)) c α Λ)

theorem background_eom (α l t : ℝ) (Λ c bare H J E a : ℂ) (v : ℝ → ℂ)
    (hΛ : Λ ≠ 0) (hv : HasDerivAt v a t) :
    (deriv (fun s : ℝ => deriv (fun e => homogeneous α l s Λ c bare H J (v s) e) E) t =
      deriv (fun j => homogeneous α l t Λ c bare H j (v t) E) J) ↔
    a + 3*v t + (bare+(1-c)*(l:ℂ)^2)*H = α * exp (ix l*t) := by
  have mom (s : ℝ) :
      deriv (fun e => homogeneous α l s Λ c bare H J (v s) e) E = exp (3*(s:ℂ))*v s := by
    exact ((((hasDerivAt_id' E).mul_const (v s)).sub_const (bare*H*J) |>.add_const
      (interaction (-((l:ℂ)*Λ)^2) H J (z l s) (conj (z l s)) c α Λ)).const_mul
        (exp (3*(s:ℂ)))).deriv.trans (by ring)
  have force : deriv (fun j => homogeneous α l t Λ c bare H j (v t) E) J =
      exp (3*(t:ℂ)) * (-(bare+(1-c)*(l:ℂ)^2)*H + α * exp (ix l*t)) := by
    have u := hasDerivAt_id' J
    have f := (((u.const_mul (bare*H)).const_sub (E*v t)).add
      ((u.const_mul ((1-c)/Λ^2*(-((l:ℂ)*Λ)^2)*H)).add
        (((u.const_mul (conj (z l t))).const_add (z l t*H)).const_mul (α:ℂ)))).const_mul
          (exp (3*(t:ℂ)))
    refine f.deriv.trans ?_
    rw [dagger_phase]
    field_simp
    ring
  simp_rw [mom]
  erw [force, ((((dreal t).const_mul 3).cexp).mul hv).deriv]
  rw [show exp (3*(t:ℂ)) * (3*1) * v t + exp (3*(t:ℂ))*a =
    exp (3*(t:ℂ))*(3*v t + a) by ring, mul_right_inj' (exp_ne_zero _)]
  constructor <;> intro e <;> linear_combination e

end MWZ.Action
