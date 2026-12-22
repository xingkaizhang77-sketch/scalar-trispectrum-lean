module
public import MWZ.SpectrumLarge
/-! Compare the two identified pieces with the leading collapsed wave.
No statement about exchanging the soft, hard-ratio and mass limits or
about eliminating other channels is used in this comparison. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Span MWZ.Probe Clock.Paper
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)

theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0<p.l)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    let K := sortedMom (X 0)
    let k := mag (X 0 1)
    let r := mag (X 0 3)
    let z : ℂ := TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s
    let j := oscillation K p.α p.Λ p.c p.l p.m
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - Local.four p t (X 0) w w)
      pos0 (𝓝 (integralSum p K w 0 1 + Link.complementary w p (X 0)))) ∧
    Mean.Converges (Local.four p s (X 0)) z ∧ Mean.Converges (Mean.split p H s) (z-j) ∧
    Tendsto (fun t => tested p K t + released p K t.2) path (𝓝 0) ∧
    (∀ h : ℝ, 0<h → oscillation (change K h) p.α p.Λ p.c p.l p.m =
      (h:ℂ)^(9/2:ℂ)*released p K h) ∧
    (p.c = 1 → Tendsto (tested p K) path (𝓝 0)) ∧
    (0<p.c → p.c<1 → ∀ y : ℂ, ¬Tendsto (tested p K) path (𝓝 y)) ∧
    (p.m < p.l → Tendsto (fun n : ℝ => (n:ℂ) *
      ((TeX.collapsedFinite p.α p.Λ p.c (n*p.l) (n*p.m) k k r r s:ℂ) -
        oscillation K p.α p.Λ p.c (n*p.l) (n*p.m) -
        TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r+r) (k*k*r*r))) atTop (𝓝 0)) := by
  intro K k r z j
  obtain ⟨raw,_,value,_,_,_,_,sc,lim,atOne,non⟩ := check p H g pot hg hlam ha hs
  have x : 0 < k := H.lower.trans_le (H.refband 1 (by decide)).1
  have y : 0 < r := H.lower.trans_le (H.refband 3 (by decide)).1
  refine ⟨raw,value,?_,lim,fun h hh => ?_,atOne,non,fun hr => ?_⟩
  · unfold j
    rw [← restore _ p ha]
    exact (Mean.result p H g pot hg hlam ha hs).2.2.2
  · rw [← restore _ p ha]
    exact sc h hh
  · exact comparison K (Trace.pos H 1) (Trace.pos H 3) p.α p.c p.scale_pos
      (Action.mu_pos p.principal) hr x x y y hs
end MWZ.Spectrum
