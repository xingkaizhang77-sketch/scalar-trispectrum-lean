module
public import Clock.AppendixC
public import Clock.Normalize

/-! The normalized curvature bispectrum (C.9)–(C.11). In the
equal-hard configuration both oscillations are retained, even when
the difference frequency is zero. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper.AppendixC
open InIn

variable {α Λ c l m k q y : ℝ}

/-- Apply the curvature and power spectrum conversion (C.9) to
the real, orientation-summed observable. -/
def normalized (l Λ k q : ℝ) (F : Reg) : Reg := fun e a =>
  ↑(shape3 (l*Λ) k q (F e a).re)

def fWave (α Λ l p w : ℝ) (A : ℂ) :=
  -2 * fOsc l α Λ ‖A‖ * (p/2)^(-(3/2:ℝ)) * Real.cos (w*Real.log p - A.arg)

lemma envelope {p : ℝ} (hp : 0 < p) :
    (p/2)^(-(3/2:ℝ)) = p^(-(3/2:ℝ)) * (2*Real.sqrt 2) := by
  rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_one,Real.sqrt_eq_rpow]

lemma normalized_wave (α w : ℝ) (A : ℂ) (hl : 0 < l) (hΛ : 0 < Λ)
    (hk : 0 < k) (hq : 0 < q) :
    shape3 (l*Λ) k q (α^2*(k+k)^3/(2*Λ^3*(k*k*q)^3) * oscillatory ((k+k)/q) w A) =
    fWave α Λ l ((k+k)/q) w A := by
  rw [← two_mul, squeezedShape _ _ _ _ _ _ hl hΛ hk hq,fWave,envelope (by positivity)]
  unfold fOsc oscillatory
  ring

lemma normalize_eval {F : Reg} {v : ℝ} (h : Evaluates F (v:ℂ)) (l Λ k q : ℝ) :
    Evaluates (normalized l Λ k q F) (shape3 (l*Λ) k q v) := by
  exact h.map (fun z => ↑(shape3 (l*Λ) k q z.re)) (by unfold shape3;fun_prop)

theorem curvature_branch (D : Diagram) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (hk : 0 < k) (hq : 0 < q) (hy : y=m ∨ y= -m) :
    let p := (k+k)/q
    Evaluates (normalized l Λ k q (orientations (squeezedNorm α Λ k k q)
      (branch D α c l m y p))) (fWave α Λ l p (l+y) (coef D α c l m y)) := by
  intro p
  have hn : y ≠ 0 := by rcases hy with rfl|rfl <;> simp [hm.ne']
  have hs : y^2=m^2 := by rcases hy with rfl|rfl <;> simp
  have h := branch_eval (c := c) D ha hl hm hn hs (show 0 < p by unfold p; positivity)
  rw [← normalized_wave _ _ _ hl hΛ hk hq]
  apply normalize_eval
  convert (h.add h.bar).scale ((squeezedNorm α Λ k k q:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,wave_re,sub_neg_eq_add,squeezed_norm _ _ _ _ _ hΛ hk hk hq]
  simp only [ofReal_mul,ofReal_ofNat,p]
  ring

theorem curvature (D : Diagram) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (hk : 0 < k) (hq : 0 < q) :
    let p := (k+k)/q
    Evaluates (normalized l Λ k q (kernels D α Λ c l m k k q))
      (↑(fWave α Λ l p (l-m) (coef D α c l m (-m)) +
         fWave α Λ l p (l+m) (coef D α c l m m)):ℂ) := by
  intro p
  rw [← normalized_wave _ _ _ hl hΛ hk hq, ← normalized_wave _ _ _ hl hΛ hk hq]
  convert normalize_eval (finite (c := c) D ha hΛ hl hm hk hk hq) l Λ k q using 1
  apply ofReal_injective.eq_iff.mpr
  unfold shape3 signal
  ring

end Clock.Paper.AppendixC
