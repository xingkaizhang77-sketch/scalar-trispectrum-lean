module
public import Clock.FullProjection
public import Clock.OrderedExchange
public import Clock.ManuscriptFinite

/-! Identify the regulated finite-mass signals with the Appendix A,
B and C expressions extracted from main.tex. The signed mass index
in B is the negative of the imaginary index of Δ. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper.FiniteMatch
open InIn

variable {α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ}

lemma vertex (c l y : ℝ) :
    TeX.finiteVertex c l (Δ y) = AppendixA.vertex c l y := by
  rw [TeX.finiteVertex,AppendixA.vertex,ix,mul_comm I]

lemma collapsed_eq (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) :
    AppendixA.signal α Λ c l m k₁ k₂ k₃ k₄ ks =
      TeX.collapsedFinite α Λ c l m k₁ k₂ k₃ k₄ ks := by
  simp only [TeX.collapsedFinite,vertex,AppendixA.signal,AppendixA.prefactor,
    AppendixA.localSignal,AppendixA.nonlocalSignal,AppendixA.same,AppendixA.opposite,neg_mul,ofReal_add,ofReal_sub,ofReal_one]

lemma single_coefficient (c l m j r t u : ℝ) :
    TeX.singleCoefficient c l (Δ (-j)) (BD.g l m (-j)) (Q (l-j) r t u)
      (Bulk.SK.triangleQuadrature l j r t u) = AppendixB.amplitude c l m j r t u := by
  simp only [TeX.singleCoefficient,AppendixB.amplitude,ix,mul_assoc,mul_comm,mul_left_comm]

lemma single_eq (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) :
    AppendixB.formula α Λ c l m k₁ k₂ k₃ k₄ = TeX.singleFinite α Λ c l m k₁ k₂ k₃ k₄ := by
  simp only [AppendixB.formula,TeX.singleFinite,single_coefficient,AppendixC.oscillatory]

lemma squeezed_coefficient (α c l m y : ℝ) :
    TeX.squeezedCoefficient c (BD.g l m y) (TeX.finiteVertex c l (Δ y)) (↑(l+y:ℝ)) (J (l+y)) =
      AppendixC.coef .total α c l m y := by
  simp only [TeX.squeezedCoefficient,vertex,AppendixA.vertex_eq,AppendixC.coef,
    AppendixC.weight,Clock.sk,neg_mul,mul_assoc]

lemma squeezed_eq (α Λ c l m k₁ k₂ k₃ : ℝ) :
    AppendixC.signal .total α Λ c l m k₁ k₂ k₃ = TeX.squeezedFinite α Λ c l m k₁ k₂ k₃ := by
  simp only [AppendixC.signal,TeX.squeezedFinite,squeezed_coefficient α,AppendixC.oscillatory]

theorem collapsed (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Evaluates (AppendixA.integral α Λ c l m k₁ k₂ k₃ k₄ ks)
      (TeX.collapsedFinite α Λ c l m k₁ k₂ k₃ k₄ ks) := by
  rw [← collapsed_eq]
  exact AppendixA.finite _ _ _ _ _ _ _ _ _ _ ha hΛ hl hm h₁ h₂ h₃ h₄ hs

/-- Both orientations of both local powers are tested with their time-ordering
corrections. The two off-diagonal terms use the original four-branch contour. -/
theorem collapsed_ordered (j : ℕ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Ordered.EvaluatesOrdered (AppendixA.orderedIntegral α Λ c l m k₁ k₂ k₃ k₄ ks j)
      (TeX.collapsedFinite α Λ c l m k₁ k₂ k₃ k₄ ks) :=
  Ordered.transfer _ _ _ _ _ _ j _ _ (collapsed (c := c) ha hΛ hl hm h₁ h₂ h₃ h₄ hs)

/-- The large-parameter limit is taken only after the finite clock
signal is obtained. The error is absolute, including near a zero. -/
theorem collapsed_ordered_leading (j : ℕ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → Ordered.EvaluatesOrdered
      (AppendixA.orderedIntegral α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks j) (↑(A n))) ∧
      Tendsto (fun n : ℝ => n * (A n -
        TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄))) atTop (𝓝 0) := by
  refine ⟨fun n => TeX.collapsedFinite α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks,
    fun n hn => collapsed_ordered j ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
      h₁ h₂ h₃ h₄ hs,?_⟩
  simpa only [collapsed_eq] using AppendixA.leading α Λ c l m k₁ k₂ k₃ k₄ ks hΛ hm hl h₁ h₂ h₃ h₄ hs

theorem single (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (AppendixB.kernels α Λ c l m k₁ k₂ k₃ k₄)
      (TeX.singleFinite α Λ c l m k₁ k₂ k₃ k₄) := by
  rw [← single_eq]
  exact AppendixB.quadrature ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au

theorem squeezed (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    Evaluates (AppendixC.kernels .total α Λ c l m k₁ k₂ k₃)
      (TeX.squeezedFinite α Λ c l m k₁ k₂ k₃) := by
  rw [← squeezed_eq]
  exact AppendixC.finite .total ha hΛ hl hm h₁ h₂ h₃

end Clock.Paper.FiniteMatch
