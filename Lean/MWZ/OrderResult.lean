module
public import MWZ.OrderAll
/-! Physical finite-window soft expansion. Both 98-term sums (time
ordering and endpoint) have been reduced under the same integral. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Probe MWZ.Link MWZ.Moving
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)
include H

theorem combined (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (w : Cutoffs) :
    Tendsto (fun s => dyson4 w p p.BG (Y s) - Local.four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (orderedRest w p (sortedMom (X 0)) + complementary w p (X 0))) := by
  have e := Local.all_soft p H g pot hg w
  rw [Local.remaining,Order.all w p H.lower H.refband (by rw [H.zero.1,H.zero.2,add_zero])
    H.pairs] at e
  exact e

theorem compare (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) :
    (∀ w, Tendsto (fun s => dyson4 w p p.BG (Y s) - Local.four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (orderedRest w p (sortedMom (X 0)) + complementary w p (X 0)))) ∧
    (∀ s : ℝ, 0 < s → ∀ z, (Twice (Local.four p s (X 0)) z ↔
       z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
         (mag (X 0 3)) (mag (X 0 3)) s:ℂ)) ∧
       (Twice (fun l r => Local.four p s (X 0) r l) z ↔ z = paper p (X 0 1) (X 0 3) s)) :=
  ⟨combined p H g pot hg,(Local.residual_and_signal p H g pot hg ha).2⟩
end MWZ.Order
