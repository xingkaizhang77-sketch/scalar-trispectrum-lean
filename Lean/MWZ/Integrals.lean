module
public import MWZ.Trees
public import MWZ.Modes

/-! Fixed-channel identities before the clock approximation. In the first two
identities the measures a⁴ dη at both vertices are common to the two sides.
In the third they are included in μ and ν. -/
open QFT.InIn Complex MeasureTheory
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ

def sign (a : Bool) : ℂ := if a then 1 else -1

lemma phase_sign (a : Bool) : phase a = I * sign a := by cases a <;> simp [phase, sign]

/-- Build both Wightman entries from the same particle mode. -/
def heavy (h k : ℂ) : Pair :=
  ⟨QFT.Wightman.modeSum (fun _ : Unit => h) (fun _ => k),
   QFT.Wightman.modeSum (fun _ : Unit => k) (fun _ => h)⟩

lemma heavy_eq (x y : ℝ) (a b : Bool) (h k : ℂ) :
    line x y a b (heavy h k) =
      propagator (decide (y < x)) a b (h * conj k) (conj h * k) := by
  simp [line, heavy, QFT.Wightman.modeSum, mul_comm]

/-- The two charge orientations of (3.7). z and w are the phases at the two times. -/
def direct (x y : ℝ) (a b : Bool) (α Λ : ℝ) (z w : ℂ) (K : Legs) (D : Pair) :=
  tree .collapsed x y a b (-α/(2*(Λ:ℂ)^2)*z) (-α/(2*(Λ:ℂ)^2)*conj w) K D +
  tree .collapsed x y a b (-α/(2*(Λ:ℂ)^2)*conj z) (-α/(2*(Λ:ℂ)^2)*w) K D

/-- (3.8), before summation, with t = −η₁ and u = −η₂. -/
theorem direct_sk {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (a b : Bool)
    (α Λ l : ℝ) (K : Legs) (h : ℝ → ℂ) :
    direct (-t) (-u) a b α Λ (Modes.osc l t) (Modes.osc l u) K (heavy (h t) (h u)) =
      -(α:ℂ)^2 / (Λ:ℂ)^4 * sign a * sign b *
      (Modes.osc l (t/u) + Modes.osc (-l) (t/u)) *
      propagator (decide (t < u)) a b (h t * conj (h u)) (conj (h t) * h u) *
      (K 0 a * K 1 a * K 2 b * K 3 b) := by
  rw [mul_assoc _ _ (propagator ..), ← Modes.both_rotated l h a b ht hu]
  simp only [direct, evaluate, count, legs, heavy_eq, neg_lt_neg_iff,
    phase_sign, Modes.both, Modes.charged_eq, starRingEnd_self_apply]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring_nf
  simp [I_sq]
  ring

/-- Diagram (d). K' is the derivative of the fourth external propagator,
and A is the scale factor at y. The phase at the mixing vertex is conjugated. -/
def quarticMix (x y : ℝ) (a b : Bool) (α Λ c l A : ℝ) (χ z w : ℂ)
    (K : Legs) (K' : Bool → ℂ) (D : Pair) :=
  let V := I * α / (6*(Λ:ℂ)^3) * z
  tree .single x y a b V (I * α / Λ * conj w) K D +
  tree .single x y a b V (-2 * (1-(c:ℂ)) * l * χ / (Λ*A:ℂ) * conj w)
    (Function.update K 3 K') D

/-- The displayed orientation of (3.35). Adding its conjugate preserves the identity. -/
theorem single_sk (x y : ℝ) (a b : Bool) (α Λ c l A : ℝ) (χ z w : ℂ)
    (K : Legs) (K' : Bool → ℂ) (D : Pair) :
    quarticMix x y a b α Λ c l A χ z w K K' D =
      -I*α/(Λ:ℂ)^4 * sign a * sign b * (z * conj w) * line x y a b D *
        (K 0 a * K 1 a * K 2 a) *
        (I*α*K 3 b - 2*(1-(c:ℂ))*l*χ/A*K' b) := by
  simp [quarticMix, evaluate, phase_sign, count, legs, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring_nf
  simp [I_sq, I_pow_three]

/-- The nonderivative mixing in (3.22), with scale factor absorbed in ν. -/
def mix (ν : Measure ℝ) (α Λ : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs)
    (D : ℝ → ℝ → Pair) :=
  mixed ν (fun a b x y => I*α/Λ * conj (z y) * line x y a b (D x y) * K y 2 b)

lemma mix_sign (ν : Measure ℝ) (α Λ : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs)
    (D : ℝ → ℝ → Pair) (a : Bool) (x : ℝ) :
    mix ν α Λ z K D a x = -(α:ℂ)/Λ * ∑ b : Bool, sign b *
      ∫ y, conj (z y) * line x y a b (D x y) * K y 2 b ∂ν := by
  rw [mix, mixed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  rw [phase_sign]
  ring_nf
  simp [I_sq]


/-- Assign the light boundary contractions at their own insertion times. -/
def routed (K : ℝ → Legs) (x y : ℝ) : Legs := Function.update (K x) 2 (K y 2)

/-- The unprojected two-vertex bispectrum reduces to a single mixed line.
The regulated time integrations stay nested. -/
theorem squeezed_sk (μ ν : Measure ℝ) (α Λ : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs)
    (D : ℝ → ℝ → Pair) :
    (∑ a : Bool, ∫ x, ∑ b : Bool, ∫ y, tree .squeezed x y a b
      (-α/(2*(Λ:ℂ)^2)*z x) (I*α/Λ * conj (z y)) (routed K x y) (D x y) ∂ν ∂μ) =
    -I*α/(Λ:ℂ)^2 * ∑ a : Bool, sign a *
      ∫ x, z x * K x 0 a * K x 1 a * mix ν α Λ z K D a x ∂μ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mix, mixed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [evaluate, count, legs, routed, phase_sign]
  ring

/-- Sum both contour indices and integrate at finite regulator. The measure
contains the two scale factors. Coordinates are t = −η₁ and u = −η₂. -/
def sumSK (ρ : Measure (ℝ × ℝ)) (F : Bool → Bool → ℝ → ℝ → ℂ) :=
  ∑ a : Bool, ∑ b : Bool, ∫ p, F a b p.1 p.2 ∂ρ

lemma sumSK_eq (ρ : Measure (ℝ × ℝ)) (F G : Bool → Bool → ℝ → ℝ → ℂ) (C : ℂ)
    (hρ : ∀ᵐ p ∂ρ, 0 < p.1 ∧ 0 < p.2)
    (h : ∀ a b t u, 0 < t → 0 < u → F a b t u = C * sign a * sign b * G a b t u) :
    sumSK ρ F = C * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p, G a b p.1 p.2 ∂ρ := by
  rw [sumSK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hρ] with p hp
  rw [h a b _ _ hp.1 hp.2]
  ring

/-- Full branch sum of (3.8), including both charge orientations. -/
theorem direct_integral (ρ : Measure (ℝ × ℝ)) (hρ : ∀ᵐ p ∂ρ, 0 < p.1 ∧ 0 < p.2)
    (α Λ l : ℝ) (K : ℝ → ℝ → Legs) (h : ℝ → ℂ) :
    sumSK ρ (fun a b t u => direct (-t) (-u) a b α Λ (Modes.osc l t) (Modes.osc l u)
      (K t u) (heavy (h t) (h u))) =
    -(α:ℂ)^2/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      (Modes.osc l (p.1/p.2) + Modes.osc (-l) (p.1/p.2)) *
      line (-p.1) (-p.2) a b (heavy (h p.1) (h p.2)) * legs (K p.1 p.2) a b .collapsed ∂ρ := by
  refine sumSK_eq ρ _ (fun a b t u => (Modes.osc l (t/u) + Modes.osc (-l) (t/u)) *
    line (-t) (-u) a b (heavy (h t) (h u)) * legs (K t u) a b .collapsed) _ hρ ?_
  intro a b t u ht hu
  rw [direct_sk ht hu a b α Λ l _ h, heavy_eq]
  simp only [neg_lt_neg_iff, legs, mul_assoc]

/-- The sum of the displayed orientation and its complex conjugate. -/
def oriented (v : ℂ) := v + conj v

/-- (3.35), with both soft interactions. K' denotes the conformal-time derivative. -/
theorem single_integral (ρ : Measure (ℝ × ℝ)) (hρ : ∀ᵐ p ∂ρ, 0 < p.1 ∧ 0 < p.2)
    (α Λ c l : ℝ) (χ : ℂ) (A : ℝ → ℝ) (K : ℝ → ℝ → Legs)
    (K' : ℝ → Bool → ℂ) (h : ℝ → ℂ) :
    oriented (sumSK ρ (fun a b t u => quarticMix (-t) (-u) a b α Λ c l (A u) χ
      (Modes.osc l t) (Modes.osc l u) (K t u) (K' u) (heavy (h t) (h u)))) =
    oriented (-I*α/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      let E := K p.1 p.2
      Modes.osc l (p.1/p.2) * line (-p.1) (-p.2) a b (heavy (h p.1) (h p.2)) *
        (E 0 a * E 1 a * E 2 a) *
        (I*α*E 3 b - 2*(1-(c:ℂ))*l*χ/A p.2*K' p.2 b) ∂ρ) := by
  apply congrArg oriented
  refine sumSK_eq ρ _ (fun a b t u =>
    let E := K t u
    Modes.osc l (t/u) * line (-t) (-u) a b (heavy (h t) (h u)) * (E 0 a * E 1 a * E 2 a) *
      (I*α*E 3 b - 2*(1-(c:ℂ))*l*χ/A u*K' u b)) _ hρ ?_
  intro a b t u ht hu
  have hz := (Modes.phases l (k := 1) (t := u) (u := t) one_pos hu ht).1
  rw [one_mul, one_mul, mul_comm] at hz
  rw [single_sk, hz]
  simp only [mul_assoc]

/-- (C.1). The supplied linear map extracts the oscillatory mixed leg, including
the soft integration, for each fixed hard time and branch. -/
theorem squeezed_projected (μ : Measure ℝ) (α Λ : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs)
    (D : ℝ → ℝ → Pair) (cut : Bool → ℝ → (Bool → ℝ → ℂ) →ₗ[ℂ] ℂ) :
    (∑ a : Bool, ∫ x, cut a x (fun b y => tree .squeezed x y a b
      (-α/(2*(Λ:ℂ)^2)*z x) (I*α/Λ * conj (z y)) (routed K x y) (D x y)) ∂μ) =
    -I*α/(Λ:ℂ)^2 * ∑ a : Bool, sign a * ∫ x,
      z x * K x 0 a * K x 1 a * cut a x (fun b y =>
        phase b * (I*α/Λ * conj (z y) * line x y a b (D x y) * K y 2 b)) ∂μ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← mul_assoc]
  conv_rhs => rw [← smul_eq_mul, ← map_smul]
  congr 1
  funext b y
  simp [evaluate, count, legs, routed, phase_sign]
  ring

end MWZ
