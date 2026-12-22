module
public import MWZ.Dyson
public import MWZ.Background
public import MWZ.Light

/-! Read the nonderivative monomials and the derivative mixing from the
Taylor coefficients in MWZ.Action. Combine their regulated Dyson sums. -/
open Complex MeasureTheory
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Dyson
open Action Route

/-- Unit substitutions isolate the four routed monomials in the Taylor
polynomials. The background drops out of their nonderivative parts. -/
def source (α Λ : ℝ) (z : ℝ → ℂ) : Coeff :=
  ![fun x => cubic 0 α Λ 0 (z x) (conj (z x)) 0 0 1 0 0 1 0,
    fun x => cubic 0 α Λ 0 (z x) (conj (z x)) 0 0 1 0 0 0 1,
    fun x => quartic 0 α Λ (z x) (conj (z x)) 1 0 1 0,
    fun x => mixing 0 α Λ 0 (z x) (conj (z x)) 0 0 1 0 0 1]

/-- Replace the nonderivative mixing by its derivative partner. A converts
ξ' to ξ̇. The differentiated external leg is supplied in dLeg. -/
def derivative (α Λ c l : ℝ) (B : ℂ) (A : ℝ → ℝ) (z : ℝ → ℂ) : Coeff :=
  Function.update (source α Λ z) 3 (fun x =>
    mixing c α Λ l (z x) (conj (z x)) B (conj B) 0 (1/(A x:ℂ)) 0 1)

def dLeg (K : ℝ → Legs) (K' : ℝ → Bool → ℂ) (x : ℝ) := Function.update (K x) 3 (K' x)

variable (α Λ c l : ℝ) (B : ℂ) (A : ℝ → ℝ) (z : ℝ → ℂ)
  (K : ℝ → Legs) (K' : ℝ → Bool → ℂ) (h : ℝ → ℂ)

/-- The samples in source recover precisely the terms with no light-field
derivatives at arbitrary c, frequency and background. The remaining two
single-heavy words have opposite charges to the routed quartic and mixing. -/
theorem readout (t : ℝ) (X S T : ℂ) :
    let Z := z t
    let W := conj Z
    let P := source α Λ z
    let R := source α Λ (fun s => conj (z s))
    mixing c α Λ l Z W B (conj B) X 0 S T =
      -R 3 t*X*S + P 3 t*X*T ∧
    cubic c α Λ l Z W B (conj B) X 0 0 S T =
      P 0 t*X^2*S + P 1 t*X^2*T ∧
    quartic c α Λ Z W X 0 S T =
      P 2 t*X^3*S - R 2 t*X^3*T := by
  simp [source, mixing, cubic, quartic]
  constructor <;> ring

theorem collapsed_term (a b : Bool) (x y : ℝ) :
    term collapsed (source α Λ z) K h a b x y +
    term collapsed (source α Λ (fun t => conj (z t))) K h a b x y =
    direct x y a b α Λ (z x) (z y) (join collapsed K x y) (heavy (h x) (h y)) := by
  simp [term, source, left, right, cubic, direct, div_eq_mul_inv, mul_inv_rev]
  ring_nf

theorem single_term (a b : Bool) (x y : ℝ) :
    term single (source α Λ z) K h a b x y +
    term single (derivative α Λ c l B A z) (dLeg K K') h a b x y =
    quarticMix x y a b α Λ c l (A y) B (z x) (z y) (join single K x y) (K' y)
      (heavy (h x) (h y)) := by
  have hj : join single (dLeg K K') x y = Function.update (join single K x y) 3 (K' y) := by
    funext i
    by_cases e : i = 3
    · subst i; simp [join, dLeg]
    simp [join, dLeg, e]
  simp [term, hj, source, derivative, left, right, mixing, quartic, quarticMix,
    div_eq_mul_inv, mul_inv_rev]
  ring_nf

theorem squeezed_term (a b : Bool) (x y : ℝ) :
    term squeezed (source α Λ z) K h a b x y =
    tree squeezed x y a b (-α/(2*(Λ:ℂ)^2)*z x) (I*α/Λ * conj (z y))
      (routed K x y) (heavy (h x) (h y)) := by
  simp [term, source, left, right, cubic, mixing, evaluate, legs, join, routed]
  ring

variable (μ : Measure ℝ) [SFinite μ]

def finite (μ : Measure ℝ) (τ : ℝ → ℝ) (d : Route) (C : Coeff) (K : ℝ → Legs)
    (h : ℝ → ℂ) : Prop :=
  ∀ a b, Integrable (fun p : ℝ × ℝ => term d C K h a b (τ p.1) (τ p.2)) (μ.prod μ)

private theorem combine {τ : ℝ → ℝ} {d : Route} {C E : Coeff} {K J : ℝ → Legs}
    {h : ℝ → ℂ} (hc : finite μ τ d C K h) (he : finite μ τ d E J h)
    (F : Bool → Bool → ℝ → ℝ → ℂ)
    (hf : ∀ a b x y, term d C K h a b (τ x) (τ y) + term d E J h a b (τ x) (τ y) =
      F a b x y) :
    order μ τ d C K h + order μ τ d E J h = sumSK (μ.prod μ) F := by
  rw [order_eq, order_eq, sumSK, sumSK, sumSK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_add (hc a b) (he a b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => hf a b p.1 p.2)

def phaseAt (l x : ℝ) := Action.z l (-Real.log (-x))

/-- Direct exchange, both charges, with t,u = −η₁,−η₂. -/
theorem to_direct (hp : ∀ᵐ p ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2)
    (hf : finite μ Neg.neg collapsed (source α Λ (phaseAt l)) K h)
    (hg : finite μ Neg.neg collapsed (source α Λ (fun t => conj (phaseAt l t))) K h) :
    order μ Neg.neg collapsed (source α Λ (phaseAt l)) K h +
    order μ Neg.neg collapsed (source α Λ (fun t => conj (phaseAt l t))) K h =
    -(α:ℂ)^2/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      (Modes.osc l (p.1/p.2) + Modes.osc (-l) (p.1/p.2)) *
      line (-p.1) (-p.2) a b (heavy (h (-p.1)) (h (-p.2))) *
      legs (join collapsed K (-p.1) (-p.2)) a b collapsed ∂μ.prod μ := by
  refine Eq.trans ?_ (direct_integral _ hp α Λ l (fun t u => join collapsed K (-t) (-u))
    (fun t => h (-t)))
  apply combine μ hf hg
  intro a b x y
  rw [collapsed_term]
  simp only [phaseAt, conformal]; simp

/-- Single-soft exchange, including both terms of the mixing. -/
theorem to_single (hp : ∀ᵐ p ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2)
    (hf : finite μ Neg.neg single (source α Λ (phaseAt l)) K h)
    (hg : finite μ Neg.neg single (derivative α Λ c l B A (phaseAt l)) (dLeg K K') h) :
    oriented (order μ Neg.neg single (source α Λ (phaseAt l)) K h +
      order μ Neg.neg single (derivative α Λ c l B A (phaseAt l)) (dLeg K K') h) =
    oriented (-I*α/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      Modes.osc l (p.1/p.2) * line (-p.1) (-p.2) a b (heavy (h (-p.1)) (h (-p.2))) *
        (K (-p.1) 0 a * K (-p.1) 1 a * K (-p.1) 2 a) *
        (I*α*K (-p.2) 3 b - 2*(1-(c:ℂ))*l*B/A (-p.2)*K' (-p.2) b) ∂μ.prod μ) := by
  refine Eq.trans ?_ (single_integral _ hp α Λ c l B (fun t => A (-t))
    (fun t u => join single K (-t) (-u)) (fun t => K' (-t)) (fun t => h (-t)))
  apply congrArg oriented
  apply combine μ hf hg
  intro a b x y
  rw [single_term]
  simp only [phaseAt, conformal]; simp

/-- Squeezed exchange before projecting the mixed leg. -/
theorem to_mixed (hf : finite μ id squeezed (source α Λ z) K h) :
    order μ id squeezed (source α Λ z) K h =
      -I*α/(Λ:ℂ)^2 * ∑ a : Bool, sign a *
        ∫ x, z x * K x 0 a * K x 1 a * mix μ α Λ z K (fun t u => heavy (h t) (h u)) a x ∂μ := by
  rw [order_eq, sumSK, ← squeezed_sk]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [id_eq, ← squeezed_term]
  rw [integral_finsetSum (f := fun b x => ∫ y, term squeezed (source α Λ z) K h a b x y ∂μ)
    Finset.univ (fun b _ => (hf a b).integral_prod_left)]
  exact Finset.sum_congr rfl fun b _ => integral_prod _ (hf a b)

omit [SFinite μ] in
/-- The same selected term with a supplied linear clock extraction. -/
theorem to_projected (cut : Bool → ℝ → (Bool → ℝ → ℂ) →ₗ[ℂ] ℂ) :
    (∑ a : Bool, ∫ x, cut a x (fun b y =>
      term squeezed (source α Λ z) K h a b x y) ∂μ) =
    -I*α/(Λ:ℂ)^2 * ∑ a : Bool, sign a * ∫ x,
      z x * K x 0 a * K x 1 a * cut a x (fun b y =>
        QFT.InIn.phase b * (I*α/Λ * conj (z y) *
          line x y a b (heavy (h x) (h y)) * K y 2 b)) ∂μ := by
  simp_rw [squeezed_term]
  exact squeezed_projected μ α Λ z K (fun x y => heavy (h x) (h y)) cut

end MWZ.Dyson
