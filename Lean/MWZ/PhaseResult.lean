module
public import MWZ.PhaseExamples
/-! No restriction between the two hard scales or between λ and μ. -/
open Filter Clock
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window Geometry MWZ.Moving
theorem for_scales (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) {k u : ℝ} (hk : 0<k) (hu : 0<u) :
    ∃ Y, Family Y (quad k u) (min k u) (min k u) (max k u) ∧
    ∀ s : ℝ, 0<s →
      (∀ w, Tendsto (source p Y w s) atTop (𝓝 (diagonal p s (quad k u 0) w w))) ∧
      ∀ z, Twice (diagonal p s (quad k u 0)) z ↔ z = (a24 p.α p.Λ p.c p.l p.m k u s : ℂ) := by
  obtain ⟨Y,H⟩ := realizable hk hu
  refine ⟨Y,H,fun s hs => ?_⟩
  have v := signal p H g pot hg hs ha
  obtain ⟨_,b,_,d⟩ := lengths hk hu (Set.left_mem_Icc.mpr (lt_min hk hu).le)
  have e : printed p s (quad k u 0) = (a24 p.α p.Λ p.c p.l p.m k u s : ℂ) := by
    simp only [printed,Geometry.quad,Link.mom,b,d]
  rw [e] at v
  exact v
end MWZ.Probe
