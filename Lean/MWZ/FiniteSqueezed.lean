module
public import MWZ.SharedWave
public import Clock.AppendixC

/-! Squeezed projected trees with both signed hard exponents. The
derivative pair is integrated with its physical legs. The effective
mixing at that pair is checked independently in AppendixC.hard_read. -/
open Complex Clock Clock.InIn Clock.Paper Filter QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ

def finitePairBranch (α c l m j P : ℝ) : Reg := fun e a =>
  softGraph .squeezed
    (fun b => -pairTime P l j (Paper.hard α c l m (-j)) (phase b) e a)
    (softVertex α c l m P e a) j / (P:ℂ)^3

def finitePair (α Λ c l m k₁ k₂ k₃ : ℝ) : Reg :=
  let f := fun j => finitePairBranch α c l m j ((k₁+k₂)/k₃)
  orientations (squeezedNorm α Λ k₁ k₂ k₃) fun e a => f m e a + f (-m) e a

variable {α Λ c l m j P k₁ k₂ k₃ : ℝ}

theorem finitePairBranch_eval (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m)
    (hy : (-j)^2=m^2) (hp : 0 < P) :
    Evaluates (finitePairBranch α c l m j P)
      (phasePower P l j * AppendixC.coef .total α c l m (-j)) := by
  have e := ((AppendixC.soft_eval (c := c) (y := -j) ha hl hm hp).mul
    (pair_raw (c := c) (l := l) ha hy)).scale (phasePower P l j)
  rw [show phasePower P l j * AppendixC.coef .total α c l m (-j) =
      phasePower P l j * (c * BD.g l m (-j) *
      (V (↑(1-c:ℝ)) (ix l) (Δ (-j)) * (Clock.sk (l-j)*J (l-j)))) by
      simp only [AppendixC.coef,AppendixC.weight,← sub_eq_add_neg,mul_assoc]]
  apply e.congr
  intro e a he ha'
  have hw : (Paper.hard α c l m (-j)).w = l-j := by simp only [Paper.hard,sub_eq_add_neg]
  rw [← soft_phase hp,softAt_scale hp]
  simp only [finitePairBranch,softGraph_eq,softVertex,BD.bothLower,
      QFT.InIn.phase,ite_true,Bool.false_eq_true,ite_false,neg_neg,
    pairTime_eq P l j _ I I_sq,pairTime_eq P l j _ (-I) (by rw [neg_sq,I_sq]),
    pairAt_scale hp he ha' l j _ _ _ hw,hw]
  ring

theorem finitePair_eval (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    Evaluates (finitePair α Λ c l m k₁ k₂ k₃)
      (AppendixC.signal .total α Λ c l m k₁ k₂ k₃) := by
  have hp : 0 < (k₁+k₂)/k₃ := by positivity
  have h := (finitePairBranch_eval (c := c) ha hl hm (neg_sq _) hp).add
    (finitePairBranch_eval (c := c) (j := -m) ha hl hm (by rw [neg_neg]) hp)
  convert (h.add h.bar).scale ((squeezedNorm α Λ k₁ k₂ k₃:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,AppendixC.wave_re,AppendixC.wave_re,sub_neg_eq_add,neg_neg,
    squeezed_norm _ _ _ _ _ hΛ h₁ h₂ h₃]
  simp only [AppendixC.signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring

end MWZ
