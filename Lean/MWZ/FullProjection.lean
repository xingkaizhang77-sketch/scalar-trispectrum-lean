module
public import MWZ.FiniteCollapsed
public import MWZ.FiniteSingle
public import MWZ.FiniteSqueezed
public import Clock.FullProjection

/-! Take the large-parameter limit of the finite tree predictions.
The intermediate functions are pinned down by the regulator limits. -/
open Clock Clock.Paper Clock.InIn
@[expose] public noncomputable section
namespace MWZ
variable {α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ}

theorem single_quadrature (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (finiteSingle α Λ c l m k₁ k₂ k₃ k₄) (AppendixB.formula α Λ c l m k₁ k₂ k₃ k₄) := by
  rw [← AppendixB.signal_eq hm h₁ h₂ h₃ ar at' au]
  exact finiteSingle_eval ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au

theorem single_leading (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    let K := k₁+k₂+k₃
    Tracks 1 (fun n => finiteSingle α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄)
      (fun n => TeX.singleWave α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ (k₁/K) (k₂/K) (k₃/K)) :=
  (AppendixB.leading ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au).transfer
    (A := fun n => AppendixB.formula α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄)
    (fun _ hn => AppendixB.quadrature ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
      h₁ h₂ h₃ h₄ ar at' au)
    (fun _ hn => single_quadrature ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
      h₁ h₂ h₃ h₄ ar at' au)

theorem pair_leading (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    Tracks 2 (fun n => finitePair α Λ c (n*l) (n*m) k₁ k₂ k₃)
      (fun n => TeX.squeezedWave α Λ c (n*l) (n*m) k₁ k₂ k₃) :=
  (AppendixC.leading ha hΛ hl hm h₁ h₂ h₃).transfer
    (A := fun n => AppendixC.signal .total α Λ c (n*l) (n*m) k₁ k₂ k₃)
    (fun _ hn => AppendixC.finite .total ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃)
    (fun _ hn => finitePair_eval ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃)

theorem collapsed_leading (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Tracks 1 (fun n => FiniteCollapsed.kernels α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks)
      (fun n => TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄)) :=
  (Paper.collapsed_leading ha hΛ hl hm h₁ h₂ h₃ h₄ hs).transfer
    (A := fun n => AppendixA.signal α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks)
    (fun _ hn => AppendixA.finite _ _ _ _ _ _ _ _ _ _ ha hΛ
      (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃ h₄ hs)
    (fun _ hn => FiniteCollapsed.finite _ _ _ _ _ _ _ _ _ _ ha hΛ
      (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃ h₄ hs)

end MWZ
