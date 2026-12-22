module
public import MWZ.BDWave
public import MWZ.FiniteCollapsed
/-! Restore the same-branch clock tests on the reduced original hard
vertices. The two orientations and both off-diagonal entries are kept. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge
variable (P : MWZ.Window.Model) (p : MWZ.Window.Vec)

def orderedOriginal (k₁ k₂ k₃ k₄ ks : ℝ) (j : ℕ) (h : ℝ) : InIn.Reg :=
  if n : P.m ≠ 0 then
    let K := k₁+k₂
    let H := k₃+k₄
    fun e r => ↑(hardScale k₁ k₂ * hardScale k₃ k₄) * Ordered.exchange
      (endIntegral P p (-P.m) (neg_ne_zero.mpr n)) (endIntegral P p P.m n)
      P.l P.m |Real.log (H/K)| (AppendixA.mixedPower P.m K H ks) j h e r
  else fun _ _ => 0

theorem ordered_four (j : ℕ) (hp : MWZ.Window.mag p = 1/2)
    (ha : P.α ≠ 0) (hl : P.l ≠ 0)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Ordered.EvaluatesOrdered (orderedOriginal P p k₁ k₂ k₃ k₄ ks j)
      (↑(AppendixA.signal P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks) : ℂ) := by
  have n : P.m ≠ 0 := (Action.mu_pos P.principal).ne'
  have a := finite_four P p hp ha hl h₁ h₂ h₃ h₄ hs
  rw [signalIntegral,dite_eq_left n] at a
  have he : orderedOriginal P p k₁ k₂ k₃ k₄ ks j = fun h e r =>
      ↑(hardScale k₁ k₂ * hardScale k₃ k₄) * Ordered.exchange
      (endIntegral P p (-P.m) (neg_ne_zero.mpr n)) (endIntegral P p P.m n)
      P.l P.m |Real.log ((k₃+k₄)/(k₁+k₂))| (AppendixA.mixedPower P.m (k₁+k₂) (k₃+k₄) ks) j h e r := by
    funext h
    rw [orderedOriginal,dite_eq_left n]
  rw [he]
  exact Ordered.transfer _ _ _ _ _ _ j _ _ a

theorem common_signal (j : ℕ) (hp : MWZ.Window.mag p = 1/2)
    (ha : P.α ≠ 0) (hl : 0 < P.l)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    let T := TeX.collapsedFinite P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks
    Ordered.EvaluatesOrdered (orderedOriginal P p k₁ k₂ k₃ k₄ ks j) T ∧
    Ordered.EvaluatesOrdered (MWZ.FiniteCollapsed.orderedKernels
      P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks j) T := by
  have hm := Action.mu_pos P.principal
  refine ⟨?_, MWZ.FiniteCollapsed.ordered_finite j ha P.scale_pos hl hm h₁ h₂ h₃ h₄ hs⟩
  have b := ordered_four P p j hp ha hl.ne' h₁ h₂ h₃ h₄ hs
  rw [Paper.FiniteMatch.collapsed_eq] at b
  exact b

end MWZ.Original.Bridge
