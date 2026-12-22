module
public import MWZ.Predictions
public import MWZ.WindowSection

/-! Shared physical inputs for the finite-parameter and finite-window
theorems. The last two conclusions still start with the projected
kernels. No equality between those kernels and the finite-window
integrals is assumed or asserted. -/
open Clock Clock.Bulk Clock.InIn
@[expose] public noncomputable section
namespace MWZ.SectionSix

/-- Use the same external modes at all positive scalar momentum magnitudes
as on the vector-valued external legs in the finite diagrams. -/
theorem light_modes {p : Window.Model} (h : Window.VacuumLines p) (k : ℝ) (hk : 0 < k) :
    FreeModes.Stationary k 0 (Light.u k) (Light.du k) := by
  let v : Window.Vec := ![k,0,0]
  have hv : Window.mag v = k := by
    simp [v, Window.mag, Window.scalar, Fin.sum_univ_succ, ← pow_two, Real.sqrt_sq hk.le]
  have u := (h v (hv.symm ▸ hk)).1.1
  rwa [hv] at u

/-- One model, with the mass and background determined by its parameters.
For every channel we keep the finite SK identity separate from the
evaluation of its projected soft signal. -/
theorem finite (p : Window.Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) (hl : 0 < p.l) :
    (∃ f v : Wave, Window.EOM p g pot f v ∧ f 0 = p.BG) ∧
    (∀ (w : Cutoffs) (k : Window.Mom),
      (Window.Regular Window.collapsed k → Window.Result Window.collapsed w p p.BG k) ∧
      (Window.Regular Window.single k → Window.Result Window.single w p p.BG k) ∧
      (Window.Regular Window.squeezed k → Window.Result Window.squeezed w p p.BG k)) ∧
    Projected.Values Light.u p.α p.Λ p.c p.l p.m ∧
    (∀ (j : ℕ) (k₁ k₂ k₃ k₄ ks : ℝ), 0 < k₁ → 0 < k₂ → 0 < k₃ → 0 < k₄ → 0 < ks →
      Ordered.EvaluatesOrdered
        (FiniteCollapsed.orderedKernels p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄ ks j)
        (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄ ks)) := by
  obtain ⟨_,lines,_,f,v,h,_,_,sums⟩ := Window.from_action p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have bg : f 0 = p.BG := by rw [eq]; simp [driven,Window.Model.BG,Window.Model.m]
  rw [bg] at sums
  refine ⟨⟨f,v,h,bg⟩,sums,?_,?_⟩
  · exact (Projected.finite p.α p.Λ p.M2 p.c p.l ha p.scale_pos hl p.principal).2
      Light.u Light.du (light_modes lines)
  · intro j _ _ _ _ _ h₁ h₂ h₃ h₄ hs
    exact FiniteCollapsed.ordered_finite j ha p.scale_pos hl (Action.mu_pos p.principal)
      h₁ h₂ h₃ h₄ hs

end MWZ.SectionSix
