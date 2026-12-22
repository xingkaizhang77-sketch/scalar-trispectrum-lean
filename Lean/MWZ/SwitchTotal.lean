module
public import MWZ.SwitchOrders
/-! A.24 from the complete Hankel channel with the same real switch on
every vertex. The plus combination is kept intact, including ordering. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
  {ι : Type} {l : Filter ι} {E S : ι → ℝ} (soft : Tendsto S l pos0)
  (release : Tendsto E l pos0)
  (rate : Tendsto (fun t => Tilt.rate (S t) (E t)) l (𝓝 0))

include H soft release rate in
theorem paper (ha : p.α ≠ 0) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    (∀ w, Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - bothSoft w p 0 (X 0) s -
      independent w p 0 (X 0)) pos0 (𝓝 (Link.complementary w p (X 0)))) ∧
    (∃ C : ℝ, 0≤C ∧ ∀ ε : ℝ, 0<ε → ε≤1 → ∀ s : ℝ, 0<s → ∀ K : Mom,
      HardBand d D K → K 0+K 1+(K 2+K 3)=0 → mag (K 0+K 1)=s →
      Tilt.Bounded (C*(s^2/ε^23)) (discrepancy p K s ε)) ∧
    (∀ W : ι → Cutoffs, Tendsto (fun x =>
      channelPart (W x) p (E x) X (S x) false -
      independent (W x) p (E x) (X 0)) l (𝓝 0)) ∧
    (∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e≤1 →
      Tendsto (fun t => channelPart (windowAt t) p e X s true) Tilt.ends
        (𝓝 (full p e X s))) ∧
    Tendsto (fun z : ι × ℝ × ℝ =>
      channelPart (windowAt z.2) p (E z.1) X (S z.1) true -
      printed p (S z.1) (X 0)) (l.curry Tilt.ends) (𝓝 0) ∧
    Tendsto (fun t => full p (E t) X (S t) - printed p (S t) (X 0)) l (𝓝 0) ∧
    (∀ k r : ℝ, 0<k → 0<r → let B := Geometry.quad k r
      (∃ Y, Family Y B (min k r) (min k r) (max k r)) ∧
      Tendsto (fun t : ℝ × ℝ => full p t.1 B t.2 - printed p t.2 (B 0)) path (𝓝 0) ∧
      Tendsto (fun s : ℝ => full p (s^((1:ℝ)/24)) B s - printed p s (B 0)) pos0 (𝓝 0)) := by
  refine ⟨fun w => dyson w p H g pot hg, uniform p H.lower H.upper,
    fun W => extraction p H soft (positive release) rate W false, measured p H,
    nonlocal_check p H soft release rate ha,endpoint_check p H soft release rate ha,?_⟩
  intro k r hk hr B
  obtain ⟨Y,h⟩ := Geometry.realizable hk hr
  exact ⟨⟨Y,h⟩,paths p h ha⟩
end MWZ.Switch
