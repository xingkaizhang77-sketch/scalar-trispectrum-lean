module
public import MWZ.Waves
public import Clock.Waveforms
/-! The momentum-dependent projected trees and the manuscript targets. -/
open Clock Clock.Paper Clock.InIn Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ

/-- Wick and Dyson sums in the same projected sector as the integral theorem. -/
theorem waveforms (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l) :
    Waveforms α Λ c l m (fourAt α c) (threeAt α c) (MWZ.singleAt α c) := by
  obtain ⟨L,B,T⟩ := Paper.waveforms α Λ c l m ha hΛ hm hl
  refine ⟨?_,?_,?_⟩
  · simpa only [fourAt_eq] using L
  · simpa only [threeAt_eq] using B
  · intro k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ K r t u ar at' au
    obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
    apply (T k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ ar at' au).congr
    intro n hn
    have hp : 0 < K/k₄ := by unfold K; positivity
    rw [MWZ.singleAt_eq α c _ _ r t u _ hp (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn)
      hr ht hu hs ar at' au]

/-- Independent scan in the dilation variable with both Wick orderings. -/
theorem scan (α c l m : ℝ) (j : ℕ) (ha : α ≠ 0) (hm : 0 < m) :
    ∃ F : Wave, (∀ h, 0 < h → Evaluates (fourScan α c l m j h) (F h)) ∧
      Tendsto (fun h => F h - (↑(localWave c l m h⁻¹) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simp only [fourScan_eq]
  exact collapsed_scan α c l m j ha hm

end MWZ
