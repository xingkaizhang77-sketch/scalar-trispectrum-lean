module
public import PhyslibAlpha.QFT.Wightman
public import PhyslibAlpha.QFT.InIn.Exchange
public import Clock.Wightman

/-! Wightman contraction, external legs and phases for the two charge orientations.
Use positive t = −η here. The tree kernels in MWZ.Trees take η itself. -/
open Complex MeasureTheory Clock Clock.BD
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Modes

/-- One particle mode, with two late-time powers. The common t^(3/2) is stripped. -/
def mode (A B z : ℂ) : Unit → ℂ := fun _ => A * z + B * conj z

/-- The two cross terms have the same weight in D_< and D_>. -/
def crossTerms (A B z w : ℂ) : ℂ :=
  let u := conj B * A * (z * w)
  u + conj u

lemma coherent (A B z w : ℂ) :
    QFT.Wightman.modeSum (mode A B w) (mode A B z) =
      ↑(normSq A) * (conj z * w) + ↑(normSq B) * (z * conj w) + crossTerms A B z w := by
  simp only [QFT.Wightman.modeSum, Fintype.sum_unique, mode, crossTerms, map_add, map_mul,
    starRingEnd_apply, star_star, ← mul_conj]
  ring

/-- Treating the two powers as two independent oscillators drops exactly the nonlocal part. -/
lemma lost_interference (A B z w : ℂ) :
    QFT.Wightman.modeSum (mode A B w) (mode A B z) -
      QFT.Wightman.modeSum (fun b : Bool => if b then A * w else B * conj w)
        (fun b : Bool => if b then A * z else B * conj z) = crossTerms A B z w := by
  rw [coherent]
  simp only [QFT.Wightman.modeSum, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    star_mul, starRingEnd_apply, star_star, ← mul_conj]
  ring

/-- Positive-base powers, keeping the 2^(-iμ) in Clock.BD.late. -/
def osc (m x : ℝ) : ℂ := Complex.exp (ix (m * Real.log x))

lemma phases {k t u : ℝ} (m : ℝ) (hk : 0 < k) (ht : 0 < t) (hu : 0 < u) :
    conj (osc m (k*t)) * osc m (k*u) = osc m (u/t) ∧
    osc m (k*t) * osc m (k*u) = osc m (k^2*t*u) := by
  simp only [osc, ← Complex.exp_conj, ← Complex.exp_add, ix, map_mul, conj_ofReal, conj_I,
    Real.log_mul hk.ne' ht.ne', Real.log_mul hk.ne' hu.ne', Real.log_div hu.ne' ht.ne',
    Real.log_mul (by positivity : k^2*t ≠ 0) hu.ne', Real.log_mul (by positivity : k^2 ≠ 0) ht.ne',
    Real.log_pow]
  push_cast
  constructor <;> congr 1 <;> ring

/-- eq:heavy-propagator-local-nonlocal, divided by (tu)^(3/2), in the two-power truncation. -/
lemma late_lesser {k t u m : ℝ} (hk : 0 < k) (ht : 0 < t) (hu : 0 < u) (hm : 0 < m) :
    let h := fun x => mode (late m) (late (-m)) (osc m (k*x))
    let Z := relativePhase m * osc m (k^2*t*u)
    QFT.Wightman.modeSum (h u) (h t) =
      ↑(thermal m) * (osc m (u/t) + ↑(decay m ^ 2) * osc m (t/u) +
        ↑(decay m) * (Z + conj Z)) := by
  dsimp only
  obtain ⟨a, b⟩ := phases m hk ht hu
  rw [coherent, late_low, late_norm m hm, a, mul_comm _ (conj (osc _ _)),
    (phases m hk hu ht).1, crossTerms, coherence m hm, b]
  simp only [ofReal_mul, map_mul, conj_ofReal]
  ring

/-- eq:app-same-propagator-large-R. The commutator is independent of soft momentum. -/
lemma late_commutator {k t u m : ℝ} (hk : 0 < k) (ht : 0 < t) (hu : 0 < u) (hm : 0 < m) :
    let h := fun x => mode (late m) (late (-m)) (osc m (k*x))
    QFT.Wightman.modeSum (h t) (h u) - QFT.Wightman.modeSum (h u) (h t) =
      ↑(thermal m) * (1 - ↑(decay m ^ 2)) * (osc m (t/u) - osc m (u/t)) := by
  dsimp only
  rw [late_lesser hk hu ht hm, late_lesser hk ht hu hm, show k^2*u*t = k^2*t*u by ring]
  ring

/-- eq:direct-nonderivative-integral uses x = −k₁₂η₁, y = −k₃₄η₂. -/
lemma later_iff {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (η₁ η₂ : ℝ) :
    l / k * (-k * η₁) < -l * η₂ ↔ η₂ < η₁ := by
  rw [show l / k * (-k * η₁) = -l * η₁ by field_simp]
  rw [neg_mul, neg_mul, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hl]

/-- eq:direct-exchange-sk. Individual endpoint factors may depend on the contour branch. -/
def exchange (later : Bool) (g l : ℂ) (P Q : Bool → ℂ) :=
  ∑ a : Bool, ∑ b : Bool, QFT.InIn.phase a * QFT.InIn.phase b *
    QFT.InIn.propagator later a b g l * P a * Q b

lemma exchange_sk (later : Prop) [Decidable later] (g l : ℂ) (P Q : Bool → ℂ) :
    exchange (decide later) g l P Q =
      Clock.InIn.sk l g (P true) (P false) (Q true) (Q false) later := by
  have sign : I * I = -1 := I_mul_I
  by_cases h : later <;>
    simp [exchange, QFT.InIn.phase, QFT.InIn.propagator, Clock.InIn.sk, h,
      sign] <;> ring

/-- Normalized u(η)/u(0) for one of two equal hard legs, x = −2kη. -/
def inflaton (x : ℝ) : Unit → ℂ :=
  fun _ => (1 - I*x/2) * Complex.exp (I*x/2)

/-- eq:external-propagators. The observation is later than the interaction. -/
def external (a : Bool) (x : ℝ) : ℂ :=
  QFT.InIn.propagator false a true (QFT.Wightman.modeSum (inflaton x) (inflaton 0))
    (QFT.Wightman.modeSum (inflaton 0) (inflaton x))

/-- The forward exponent is −ix. Both branches reproduce the polynomial of eq:app-vertex-integral. -/
lemma external_pair (a : Bool) (x : ℝ) :
    external a x ^ 2 = Clock.InIn.leg (QFT.InIn.phase a * x) *
      Complex.exp (-(QFT.InIn.phase a * x)) := by
  cases a <;>
    simp [external, QFT.InIn.propagator, QFT.InIn.phase, QFT.Wightman.modeSum, inflaton,
      Clock.InIn.leg, ← Complex.exp_conj, map_ofNat, mul_pow, ← Complex.exp_nat_mul] <;>
    ring_nf

open Clock.InIn

/-- Original field, eq:original-mode-expansions. For D_< contract the antiparticle
annihilation row at event 2 with the antiparticle creation row at event 1. -/
def charged (later a b : Bool) (z w h k : ℂ) :=
  QFT.InIn.propagator later a b
    (QFT.Wightman.modeSum (fun _ : Unit => z*h) (fun _ => w*k))
    (QFT.Wightman.modeSum (fun _ : Unit => conj w*k) (fun _ => conj z*h))

/-- eq:original-heavy-propagator, z = exp(−iλt₁), w = exp(−iλt₂). -/
lemma charged_eq (later a b : Bool) (z w h k : ℂ) :
    charged later a b z w h k =
      z * conj w * QFT.InIn.propagator later a b (h * conj k) (conj h * k) := by
  rw [← QFT.InIn.propagator_mul, charged]
  congr 1 <;> simp [QFT.Wightman.modeSum] <;> ring

lemma charged_flip (later a b : Bool) (z w h k : ℂ) :
    charged later (!a) (!b) (conj z) (conj w) h k = conj (charged later a b z w h k) := by
  have f := QFT.InIn.propagator_flip_oriented later a b (z * conj w) (h * conj k)
  simp only [charged_eq, QFT.InIn.propagator_mul, map_mul, starRingEnd_self_apply] at f ⊢
  exact f

lemma external_flip (c : Bool) (u : ℝ) : external (!c) u = conj (external c u) := by
  cases c <;> simp [external, QFT.InIn.propagator, QFT.Wightman.modeSum, mul_comm]

/-- Mixed line, eq:mixed-propagator-definition, using t = −2kη and u = −2kη' for k > 0.
F includes the coupling, scale factor and oscillatory phase. -/
def leaf (F h : ℝ → ℂ) (b c : Bool) (t u : ℝ) : ℂ :=
  let g := h t * conj (h u)
  F u * QFT.InIn.propagator (decide (t < u)) b c g (conj g) * external c u

/-- The Lagrangian coefficient iα/Λ on σ† produces −α/Λ in front of the branch difference. -/
lemma mixed_sign (ν : Measure ℝ) (F h : ℝ → ℂ) (b : Bool) (t : ℝ) :
    QFT.InIn.mixed ν (leaf (fun u => I * F u) h) b t =
      (∫ u, leaf F h b false t u ∂ν) - ∫ u, leaf F h b true t u ∂ν := by
  have f (c : Bool) (u : ℝ) : leaf (fun u => I * F u) h b c t u = I * leaf F h b c t u := by
    unfold leaf
    ring
  simp only [QFT.InIn.mixed, Fintype.sum_bool, QFT.InIn.phase, ite_true, Bool.false_eq_true,
    ite_false, f, ← mul_assoc, neg_mul, I_mul_I, one_mul, neg_neg, integral_neg]
  ring

/-- Reversing the mixed line exchanges its coupling with the complex conjugate. -/
lemma mixed_charge (ν : Measure ℝ) (F h : ℝ → ℂ) (t : ℝ) :
    QFT.InIn.mixed ν (leaf (fun u => conj (F u)) h) false t =
      conj (QFT.InIn.mixed ν (leaf F h) true t) := by
  let K := fun b => if b = true then leaf F h b else leaf (fun u => conj (F u)) h b
  change QFT.InIn.mixed ν K false t = conj (QFT.InIn.mixed ν K true t)
  apply QFT.InIn.mixed_flip
  intro c x u
  simp only [K, Bool.false_eq_true, ite_false, ite_true, leaf, external_flip]
  rw [map_mul _ _ (external c u), map_mul _ (F u), ← QFT.InIn.propagator_flip]
  rfl

lemma osc_cis (m x : ℝ) : osc m x = cis (m * Real.log x) := by
  apply Complex.ext <;> simp [osc, ix, cis, -ofReal_mul]

/-- eq:app-clock-structures. Set s = ±μ for the two local terms. -/
lemma local_phase {A B t u : ℝ} (l s : ℝ) (ha : 0 < A) (hb : 0 < B)
    (ht : 0 < t) (hu : 0 < u) :
    osc l (t/u) * osc s (t/u) =
      cis ((l+s)*Real.log (B/A)) * osc (l+s) (A*t) * conj (osc (l+s) (B*u)) := by
  rw [← osc_cis]
  simp only [osc, ← Complex.exp_conj, ← Complex.exp_add, ix, map_mul, conj_ofReal, conj_I,
    Real.log_mul ha.ne' ht.ne', Real.log_mul hb.ne' hu.ne', Real.log_div ht.ne' hu.ne',
    Real.log_div hb.ne' ha.ne']
  push_cast
  congr 1
  ring

/-- Clock.BD.exchangeSK takes the complex phase X^(iμ), whereas the paper's X is real.
Here s = ±μ. Each nonlocal power selects a different frequency on the two ends. -/
lemma nonlocal_phase {k A B t u : ℝ} (l s : ℝ) (hk : 0 < k) (ha : 0 < A) (hb : 0 < B)
    (ht : 0 < t) (hu : 0 < u) :
    osc l (t/u) * osc s (k^2*t*u) =
      cis (l*Real.log (B/A)) * osc s (k^2/(A*B)) * osc (l+s) (A*t) *
        conj (osc (l-s) (B*u)) := by
  rw [← osc_cis]
  have h : k^2 ≠ 0 := by positivity
  simp only [osc, ← Complex.exp_conj, ← Complex.exp_add, ix, map_mul, conj_ofReal, conj_I,
    Real.log_mul ha.ne' ht.ne', Real.log_mul hb.ne' hu.ne', Real.log_div ht.ne' hu.ne',
    Real.log_div hb.ne' ha.ne', Real.log_mul (mul_ne_zero h ht.ne') hu.ne',
    Real.log_mul h ht.ne', Real.log_div h (mul_ne_zero ha.ne' hb.ne'), Real.log_mul ha.ne' hb.ne']
  push_cast
  congr 1
  ring

/-- Both orientations of (a₁), t = −η. In the rotated variables the phases move to the vertices. -/
def both (l : ℝ) (h : ℝ → ℂ) : QFT.InIn.Line := fun a b t u =>
  charged (decide (t < u)) a b (osc l t) (osc l u) (h t) (h u) +
  charged (decide (t < u)) a b (conj (osc l t)) (conj (osc l u)) (h t) (h u)

lemma both_reverse (l : ℝ) (h : ℝ → ℂ) (a b : Bool) (t u : ℝ) :
    both l h (!a) (!b) t u = conj (both l h a b t u) := by
  rw [both, both, map_add, ← charged_flip, ← charged_flip, starRingEnd_self_apply,
    starRingEnd_self_apply, add_comm]

def pair (k p : ℝ) : QFT.InIn.Center :=
  fun a t => external a (2*k*t) * external a (2*p*t)

lemma pair_reverse (k p : ℝ) (a : Bool) (t : ℝ) :
    pair k p (!a) t = conj (pair k p a t) := by
  rw [pair, pair, external_flip, external_flip, map_mul]

/-- The two orientations together reduce to one imaginary part before any clock projection.
Real scale factors enter the regulated measures. Common couplings and normalizations are stripped. -/
lemma direct_exchange (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (l k₁ k₂ k₃ k₄ : ℝ) (h : ℝ → ℂ)
    (hi : ∀ a b, Integrable (QFT.InIn.exchangeTerm (pair k₁ k₂) (pair k₃ k₄)
      (both l h) a b) (μ.prod ν)) :
    QFT.InIn.exchange μ ν (pair k₁ k₂) (pair k₃ k₄) (both l h) =
      ↑(-2 * (∫ y, pair k₃ k₄ true y *
        QFT.InIn.attach μ (pair k₁ k₂) (both l h) true y ∂ν).im) := by
  exact QFT.InIn.exchange_eq_im μ ν _ _ _ hi (pair_reverse k₁ k₂)
    (pair_reverse k₃ k₄ true) (fun a => both_reverse l h a true)

/-- Recover the explicit vertex phase bracket in eq:direct-exchange-sk. -/
lemma both_rotated (l : ℝ) (h : ℝ → ℂ) (a b : Bool) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    both l h a b t u = (osc l (t/u) + osc (-l) (t/u)) *
      QFT.InIn.propagator (decide (t < u)) a b (h t * conj (h u)) (conj (h t) * h u) := by
  have e : osc l t * conj (osc l u) = osc l (t/u) ∧
      conj (osc l t) * conj (conj (osc l u)) = osc (-l) (t/u) := by
    simp only [map_neg, neg_neg, osc, ← Complex.exp_conj, ← Complex.exp_add, ix,
      map_mul, conj_I, conj_ofReal, Real.log_div ht.ne' hu.ne']
    push_cast
    constructor <;> congr 1 <;> ring
  rw [both, charged_eq, charged_eq, e.1, e.2, add_mul]

end MWZ.Modes
