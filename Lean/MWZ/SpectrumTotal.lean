module
public import MWZ.SpectrumTest
/-! Finite common window identities and the specified iterated limit
are separate conclusions. The other momentum routings stay explicit. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Probe
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)

include H in
theorem raw_limit (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (w : Cutoffs) (K : Mom) {h : ℝ} (hh : 0<h) (m : sortedMom (X 0) = change K h) :
    let r := phys w hh
    Tendsto (fun s => Link.dyson4 r p p.BG (Y s) - Local.four p s (X 0) r r)
      pos0 (𝓝 (integralSum p K w 0 h + Link.complementary r p (X 0))) := by
  intro r
  rw [original p K w hh,← m]
  exact Order.combined p H g pot hg r

theorem check (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0<p.l)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    let K := sortedMom (X 0)
    let z : ℂ := TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
      (mag (X 0 3)) (mag (X 0 3)) s
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - Local.four p t (X 0) w w)
      pos0 (𝓝 (integralSum p K w 0 1 + Link.complementary w p (X 0)))) ∧
    (∀ w : Cutoffs, ∀ B : Mom, ∀ h : ℝ, ∀ hh : 0<h, K = change B h → let r := phys w hh
      Tendsto (fun t => Link.dyson4 r p p.BG (Y t) - Local.four p t (X 0) r r)
        pos0 (𝓝 (integralSum p B w 0 h + Link.complementary r p (X 0)))) ∧
    Mean.Converges (Local.four p s (X 0)) z ∧
    (∀ w : Cutoffs, ∀ h : ℝ, ∀ hh : 0<h, Tendsto (fun e => integralSum p K w e h)
      pos0 (𝓝 (orderedRest (phys w hh) p (change K h)))) ∧
    (∀ a h : ℝ, Evaluates (profile p K (Trace.pos H 1) a h) (stages p K (Trace.pos H 1) a h)) ∧
    (∀ h : ℝ, Tendsto (fun a => stages p K (Trace.pos H 1) a h) atBot (𝓝 (released p K h))) ∧
    (∀ h : ℝ, 0<h → released p K h = ∑ u : Bool, pair p K u h) ∧
    (∀ h : ℝ, 0<h → Trace.harmonics p (change K h) = (h:ℂ)^(9/2:ℂ)*released p K h) ∧
    Tendsto (fun t => tested p K t + released p K t.2) path (𝓝 0) ∧
    (p.c = 1 → Tendsto (tested p K) path (𝓝 0)) ∧
    (0<p.c → p.c<1 → ∀ y : ℂ, ¬Tendsto (tested p K) path (𝓝 y)) := by
  exact ⟨fun w => by rw [anchor];exact Order.combined p H g pot hg w,
    fun w B _ hh m => raw_limit p H g pot hg w B hh m,
    (Mean.result p H g pot hg hlam ha hs).2.1,
    fun w _ hh => remove p H w hh,fun a h => first p _ (Trace.pos H 1) (Trace.pos H 2)
      (Trace.pos H 3) a h (Trace.aligned H).1.2 (Trace.aligned H).2,
    second p _ (Trace.pos H 1) hlam,
    fun _ hh => identify p _ (Trace.pos H 1) (Trace.pos H 3) hh,
    fun _ hh => exact_scale p _ (Trace.pos H 1) (Trace.pos H 3) hh,
    test p H hlam,one p H hlam,obstruction p H hlam ha⟩
end MWZ.Spectrum
