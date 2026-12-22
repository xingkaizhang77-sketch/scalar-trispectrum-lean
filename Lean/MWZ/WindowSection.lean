module
public import MWZ.WindowCross

/-! Section 6.2 ends here, at finite contour integrals. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Window

/-- The same bounded background yields the vertices for the inverse
metric at every conformal time. The homogeneous EOM uses only g₀₀. -/
theorem at_metric {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (η : ℝ) : Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric η) f := by
  obtain ⟨hg,he,hb⟩ := h
  have hm : metric η 0 = -1 := rfl
  have eq := (Action.euler_iff hg p.scale_pos p.principal).mp he
  exact Action.vertices_of_euler (U := pot) hm p.scale_pos p.principal
    ((Action.euler_iff hm p.scale_pos p.principal).mpr eq) hb

/-- Each gradient pair uses its two Fourier terms with the common
factor two from exchanging the indistinguishable boundary slots. -/
def GradientPair : Prop :=
  ∀ (k j : Vec) (x y v w : ℂ) (η : ℝ),
    Action.normSq (metric η) (grad k x v η + grad j y w η) -
      Action.normSq (metric η) (grad k x v η) -
      Action.normSq (metric η) (grad j y w η) =
    2 * (fac false k j η * v*w + fac true k j η * x*y)

/-- One background works for every finite interval and every regular
momentum assignment in each of the three channels. -/
theorem from_action (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    Families ∧ VacuumLines p ∧ GradientPair ∧
    ∃ f v : Wave, EOM p g pot f v ∧
      (∀ η, Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric η) f) ∧
      Reconstructs p (f 0) ∧
      ∀ (w : Cutoffs) (k : Mom),
      (Regular collapsed k → Result collapsed w p (f 0) k) ∧
      (Regular single k → Result single w p (f 0) k) ∧
      (Regular squeezed k → Result squeezed w p (f 0) k) := by
  obtain ⟨f,v,hf⟩ := Action.bounded_solution p.α pot hg p.scale_pos p.principal
  have h : EOM p g pot f v := ⟨hg,hf⟩
  exact ⟨families,free_inputs p,gradient_rule,f,v,h,at_metric h,reconstruct p (f 0),fun w k =>
    ⟨assemble h collapsed w k,assemble h single w k,assemble h squeezed w k⟩⟩

end MWZ.Window
