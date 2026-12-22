module
public import MWZ.SampleBoth
/-! Local and nonlocal signals from samples of one family of finite Hankel integrals. The two orders of limits are displayed separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Spectrum Clock.Paper Clock.InIn

theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α≠0) {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r) :
    let K := Geometry.quad k r 0
    (∀ h : ℝ, ∀ hh : 0<h, k≤r/h →
      let X := Geometry.quad k (r/h)
      (∃ Y, Family Y X (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
        Join.Recovery p Y (X 0) K hh) ∧
      (k<r/h → ∀ W δ, 0≤δ → Tendsto (sampled W p k r δ h) pos0 (𝓝 (Join.integral W p K δ h))) ∧
      Evaluates (result p k r h) (Local.printedLocal p k (r/h) - (h:ℂ)^(9/2:ℂ) * released p K h) ∧
      (p.c=1 → Evaluates (result p k r h) (Local.printedLocal p k (r/h))) ∧
      (∀ A, Evaluates (result p k r h) A →
        Tendsto (fun z : ℝ × ℝ × ℝ => oscillations p X A z -
          (Local.printedLocal p k (r/h) + printed p z.1 (X 0)))
          (pos0.curry Tilt.ends) (𝓝 (-((h:ℂ)^(9/2:ℂ) * released p K h))))) ∧
    (0<p.c → p.c<1 → ∀ f : ℝ → ℂ, (∀ᶠ h in pos0, Evaluates (result p k r h) (f h)) → ∀ z : ℂ,
      ¬ Tendsto (fun h : ℝ => (Local.printedLocal p k (r/h) - f h) / (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 z)) := by
  intro K
  obtain ⟨old,sep⟩ := Join.paper p g pot hg hl ha hk hr kr
  constructor
  · intro h hh le X
    obtain ⟨⟨Y,F,R⟩,_,sp⟩ := old h hh le
    have v := wave p g pot hg hl ha hk hr kr hh le
    refine ⟨⟨Y,F,R⟩,fun lt W δ hd => physical W p δ hd hk hr hh lt,v,
      fun hc => (compare p hk hr h).mpr (sp hc),?_⟩
    intro A hA
    have b := add_local p F ha A (Local.printedLocal p k (r/h))
    have c : A - Local.printedLocal p k (r/h) = -((h:ℂ)^(9/2:ℂ) * released p K h) := by
      rw [Join.unique hA v]; unfold K; ring
    rw [c] at b
    exact b
  · intro hc hn f hf
    exact sep hc hn f (hf.mono fun h u => (compare p hk hr h).mp u)

end MWZ.Sample
