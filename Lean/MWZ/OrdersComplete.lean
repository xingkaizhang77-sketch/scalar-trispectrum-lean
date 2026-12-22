module
public import MWZ.OrdersCSignal
/-! The three fixed-momentum signals and their reference windows.
The private radial and angular reduction identities are used through
their source theorems. Each time boundary here is a physical cutoff. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Window MWZ.External

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
structure Complete : Prop where
  orders : Verified D p g pot
  cut : ∀ {r m} (c : Cutoffs) (H : Vacuum r m) (F G : Wave), c.a ≤ c.b →
    ContinuousOn F (Icc c.a c.b) → ContinuousOn G (Icc c.a c.b) → m ≠ 0 →
    Four (Outermost.outer c H F G) (SK.OuterCut.source c r m F G)
  appendixB : ∀ K, Central.route D K → Four (Windowed.fullB D p K) (Central.EqB D p)
  appendixC : ∀ s, 0<s → Four (Windowed.fullC .total D p s) (Central.EqC D p s)

theorem complete (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Complete D p g pot := by
  have v := verify D p g pot hg ha hl
  have t := v.general.paths.built.tree
  obtain ⟨f,u,h,bg,_⟩ := t.background
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨K,k⟩ := t.triangle
  refine ⟨v,fun c H F G => Outermost.complete c H F G,?_,?_⟩
  · intro L l
    rw [← (t.finite L l 0).2.1]
    exact Windowed.all_B h hp ha bg l
  intro s hs
  rw [← (t.finite K k 0).2.2 s hs]
  exact Windowed.all_C .total D ha hs

theorem completeMain (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Complete D p g pot ∧
    (∀ n : ℝ, 0<n → Complete D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  refine ⟨complete D p g pot hg ha hl,?_,(main D p g pot hg ha hl).2.2⟩
  intro n hn
  apply complete D _ g pot hg
  · simpa only [Central.scale,dite_eq_left hn] using ha
  · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl

end MWZ.Orders

