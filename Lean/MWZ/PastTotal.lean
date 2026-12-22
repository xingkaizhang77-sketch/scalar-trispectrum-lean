module
public import MWZ.PastAnswer
/-! First extract the hierarchy at fixed endpoints and regulator.
Then move the endpoints independently. Remove the exponential last. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Probe MWZ.Span MWZ.Order MWZ.Spectrum MWZ.FiniteCollapsed
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

abbrev Arg := ℝ × (ℝ × ℝ) × ℝ
def test (K : Mom) (x : Arg) := Tilt.tested p K x.1 x.2

include H in
theorem waveform (hlam : 0<p.l) :
    let K := sortedMom (X 0)
    Tendsto (fun t => test p K t + released p K t.2.2) Flow (𝓝 0) := by
  intro K
  have h : Tendsto (fun t => test p K t + Tilt.harmonics p K t.1 t.2.2) Flow (𝓝 0) := by
    intro S hS
    rw [mem_map,mem_curry_iff]
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    exact Tilt.waveform p H hlam he.1 he.2.le hS
  have r := h.sub (waves p K (Trace.pos H 2) (Trace.pos H 3) (Trace.aligned H).1.2 (Trace.aligned H).2)
  rw [sub_zero] at r
  exact r.congr (fun _ => by abel)

lemma back {Z : ℝ → ℂ} {z : ℂ} (k : Tendsto (fun t => Z t.2.2) Flow (𝓝 z)) :
    Tendsto Z pos0 (𝓝 z) := by
  intro S hS
  have y : ∀ᶠ _ in pos0, ∀ᶠ _ in Tilt.surfaces, ∀ᶠ h in pos0, Z h ∈ S := k hS
  exact y.exists.choose_spec.exists.choose_spec

include H in
theorem obstruction (hlam : 0<p.l) (ha : p.α ≠ 0) (hc : 0<p.c) (h1 : p.c < 1) (z : ℂ) :
    ¬Tendsto (test p (sortedMom (X 0))) Flow (𝓝 z) := by
  intro r
  have v := (waveform p H hlam).sub r
  apply distinct p _ (Trace.pos H 1) (Trace.pos H 3) hlam ha hc h1 (0-z)
  apply back
  exact v.congr (fun _ => by abel)

include H in
theorem one (hlam : 0<p.l) (h1 : p.c=1) :
    Tendsto (test p (sortedMom (X 0))) Flow (𝓝 0) := by
  intro S hS
  rw [mem_map,mem_curry_iff]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact Tilt.special p H hlam h1 he.1 he.2.le hS

include H in
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0<p.l) (ha : p.α ≠ 0) :
    let K := sortedMom (X 0)
    (∀ w : Cutoffs, ∀ B : Mom, ∀ h : ℝ, ∀ hh : 0<h, K = change B h → let r := phys w hh
      Tendsto (fun s => Link.dyson4 r p p.BG (Y s) - Local.four p s (X 0) r r)
        pos0 (𝓝 (Tilt.integralSum p B w 0 h + Link.complementary r p (X 0)))) ∧
    (∀ w : Cutoffs, ∀ h : ℝ, ∀ hh : 0<h, Tendsto (fun e => Tilt.integralSum p K w e h)
      pos0 (𝓝 (orderedRest (phys w hh) p (change K h)))) ∧
    (∀ q u, Tendsto (Tilt.result p q u K) pos0 (𝓝 (finalCoeff p K q u))) ∧
    (∀ q u, Tendsto (coefficient p q u K) pos0 (𝓝 (finalCoeff p K q u))) ∧
    (∀ h : ℝ, 0<h → released p K h = ∑ u : Bool, Spectrum.pair p K u h) ∧
    (∀ h : ℝ, 0<h → Trace.harmonics p (change K h) = (h:ℂ)^(9/2:ℂ)*released p K h) ∧
    Tendsto (fun t => test p K t + released p K t.2.2) Flow (𝓝 0) ∧
    (p.c = 1 → Tendsto (test p K) Flow (𝓝 0)) ∧
    (0<p.c → p.c<1 → ∀ z : ℂ, ¬Tendsto (test p K) Flow (𝓝 z)) := by
  exact ⟨fun w B _ hh m => Tilt.raw p B H w g pot hg hh m,fun w _ hh => Tilt.remove p H w hh,
    fun q u => finish p q u _ (Trace.pos H 2) (Trace.pos H 3) (Trace.aligned H).1.2 (Trace.aligned H).2,
    fun q u => Past.remove p q u _ (Trace.pos H 2) (Trace.pos H 3) (Trace.aligned H).1.2 (Trace.aligned H).2,
    fun _ hh => identify p _ (Trace.pos H 1) (Trace.pos H 3) hh,
    fun _ hh => exact_scale p _ (Trace.pos H 1) (Trace.pos H 3) hh,
    waveform p H hlam,one p H hlam,obstruction p H hlam ha⟩
end MWZ.Past
