module
public import MWZ.SectionSix
public import MWZ.EndpointInputs
public import MWZ.OriginalExchange

/-! The actual finite-window Dyson expansions at the physical background.
The small parameter is the magnitude of the exchanged momentum. -/
open Clock Clock.Bulk Clock.BD.Schlafli Filter MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window

def Compare {n : ℕ} (p : Model) (w : Cutoffs) (s C : ℝ)
    (L : Layout n) (d : Spec n) (F : Signs n → Times n → ℂ) (i j : Fin n) :=
  ‖dyson (window w) L (input p p.BG d) - segment w F i j (approxMode s p.m)‖ ≤
    size w F * (C*s^2)

/-- The same constant and small-momentum neighborhood work for both charges
and all hard data. No uniform bound on the hard weights is postulated. -/
theorem internal_soft (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (w : Cutoffs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ (k : Mom) (q : Bool), mag (k 0+k 1) = s →
        (∀ x y, Compare p w s C A (specA k q x y) (weightA p k q x y) 0 1) ∧
        (0 < mag (k 3) → ∀ x y,
          Compare p w s C B (specB k q x y) (weightB p k q x y) 0 1) ∧
        (0 < mag (k 1) → 0 < mag (k 3) → ∀ x y,
          Compare p w s C Window.C (specC k q x y false) (weightC p k q x y) 0 1) := by
  obtain ⟨_,_,_,f,v,h,_,_,_⟩ := from_action p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have bg : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  obtain ⟨C,hC,H⟩ := estimate p w
  refine ⟨C,hC,?_⟩
  filter_upwards [H,self_mem_nhdsWithin] with s e hs
  intro k q he
  subst s
  unfold Compare
  rw [← bg]
  exact ⟨fun x y => softA h q x y hs e,fun h₃ x y => softB h q x y hs h₃ e,
    fun h₁ h₃ x y => softC h q x y hs h₁ h₃ e⟩

end MWZ.Window
