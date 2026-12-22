module
public import Clock.MomentumWave

/-! External contractions and changes of units. The common normalizations
use the light contractions of the contour integrals. The two external-soft
signals take the real part of one orientation, so summing the conjugate
supplies a factor of two. In the collapsed signal both orientations are
already present in the projected integral. -/
open Complex Set
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- The normalization in the light leg of Bulk.external is real. -/
lemma external_factor (k : ℝ) :
    (Bulk.extNorm k).re = 1/(2*k^3) ∧ (Bulk.extNorm k).im = 0 := by
  have e : Bulk.extNorm k = ↑(1/(2*k^3):ℝ) := by
    unfold Bulk.extNorm
    push_cast
    rfl
  rw [e,ofReal_re,ofReal_im]
  exact ⟨rfl,rfl⟩

/-- Undo the three soft-unit leg ratios in quarticAt. -/
def singleNorm (α Λ k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  let K := k₁+k₂+k₃
  let P := K/k₄
  2 * (α/Λ^3) * (α/Λ) *
    (Bulk.extNorm k₁).re * (Bulk.extNorm k₂).re * (Bulk.extNorm k₃).re *
    ((P*(k₁/K)) * (P*(k₂/K)) * (P*(k₃/K)))

/-- Undo the hard sum cubed extracted from squeezedAt. -/
def squeezedNorm (α Λ k₁ k₂ k₃ : ℝ) : ℝ :=
  2 * (α/Λ^2) * (α/Λ) * (Bulk.extNorm k₁).re * (Bulk.extNorm k₂).re *
    ((k₁+k₂)/k₃)^3

/-- Undo the 8μ/π used to normalize the projected exchange. -/
def collapsedNorm (α Λ m k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  (α/Λ^2)^2 * (Bulk.extNorm k₁).re * (Bulk.extNorm k₂).re *
    (Bulk.extNorm k₃).re * (Bulk.extNorm k₄).re *
    ((k₁+k₂)*(k₃+k₄))^(3/2:ℝ) * (8*m/Real.pi)⁻¹

lemma single_norm (α Λ k₁ k₂ k₃ k₄ : ℝ) (hΛ : 0 < Λ) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    singleNorm α Λ k₁ k₂ k₃ k₄ = α^2/(4*Λ^4*k₁^2*k₂^2*k₃^2*k₄^3) := by
  have hK : 0 < k₁+k₂+k₃ := by positivity
  simp only [singleNorm,(external_factor _).1]
  field_simp
  ring

lemma squeezed_norm (α Λ k₁ k₂ k₃ : ℝ) (hΛ : 0 < Λ) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (h₃ : 0 < k₃) :
    squeezedNorm α Λ k₁ k₂ k₃ = α^2*(k₁+k₂)^3/(2*Λ^3*(k₁*k₂*k₃)^3) := by
  simp only [squeezedNorm,(external_factor _).1]
  field_simp

lemma collapsed_norm (α Λ m k₁ k₂ k₃ k₄ : ℝ) (hΛ : 0 < Λ) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    collapsedNorm α Λ m k₁ k₂ k₃ k₄ =
      Real.pi*α^2/(128*m*Λ^4)*((k₁+k₂)*(k₃+k₄))^(3/2:ℝ)/(k₁*k₂*k₃*k₄)^3 := by
  simp only [collapsedNorm,(external_factor _).1]
  field_simp
  ring

end Clock.Paper
