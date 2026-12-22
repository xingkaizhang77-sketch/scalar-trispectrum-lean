module
public import MWZ.LocalTwice
/-! Keep the remainder as an explicit finite integral. No assumption
about its hard-ratio frequencies or its early-time average enters here. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.Link
variable (p : Model)

def four (s : ℝ) (K : Mom) (l r : Cutoffs) :=
  pairCut p K l r + diagonal p s K l r

def ordering (w : Cutoffs) (K : Mom) :=
  timeOrder w p K +
    (if mag (K 0)+mag (K 1)=mag (K 2)+mag (K 3) then tie w p 1 K else 0) -
      earlier p K w w

def remaining (w : Cutoffs) (K : Mom) :=
  ordering p w K + complementary w p K

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H

theorem all_soft (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs) :
    Tendsto (fun s => dyson4 w p p.BG (Y s) - four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (remaining p w (X 0))) := by
  have t := (unfiltered H p g pot hg w).sub_const (pairCut p (X 0) w w)
  rw [show remaining p w (X 0) = constantPart w p (X 0) + complementary w p (X 0) -
      pairCut p (X 0) w w by rw [remaining,ordering,constantPart,edge_eq];abel]
  apply t.congr
  intro s
  rw [four]
  abel

theorem read_four (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    Double (four p s (X 0)) (paper p (X 0 1) (X 0 3) s) := by
  have h := local_pair p (X 0) (H.lower.trans_le (H.refband 1 (by decide)).1)
    (H.lower.trans_le (H.refband 3 (by decide)).1) H.pairs.1 H.pairs.2 H.zero.1 H.zero.2 ha
  have r : Double (diagonal p s (X 0)) (printed p s (X 0)) :=
    ⟨read_pair p H hs ha, read_reverse p H hs ha⟩
  rw [sum_paper]
  exact h.add r

theorem residual_and_signal (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (ha : p.α ≠ 0) :
    (∀ w, Tendsto (fun s => dyson4 w p p.BG (Y s) - four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (remaining p w (X 0)))) ∧
    (∀ s : ℝ, 0 < s → ∀ z, (Twice (four p s (X 0)) z ↔
       z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1)) (mag (X 0 3)) (mag (X 0 3)) s:ℂ)) ∧
       (Twice (fun l r => four p s (X 0) r l) z ↔ z = paper p (X 0 1) (X 0 3) s)) := by
  refine ⟨all_soft p H g pot hg,fun s hs z => ?_⟩
  obtain ⟨f,b⟩ := read_four p H ha hs
  exact ⟨⟨fun h => h.unique f,fun t => t.symm ▸ f⟩,⟨fun h => h.unique b,fun t => t.symm ▸ b⟩⟩
end MWZ.Local
