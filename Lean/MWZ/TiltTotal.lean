module
public import MWZ.TiltLimit
/-! The full soft-line replacement and the ordered hierarchy test use
different regulator placements. No interchange between them is assumed. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Probe MWZ.Spectrum
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

include H in
theorem physical : band d D X :=
  (data H).mono fun _ u => ⟨u.2.1,u.2.2.1,u.2.2.2.1⟩

theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    let K := sortedMom (X 0)
    (∀ n : ℕ, ∀ e : ℝ, ∀ y : Times n,
      switch e y = ∏ j, (Real.exp (-(e*‖y j‖)) : ℂ)) ∧
    (∀ᶠ s in pos0, ∀ w : Cutoffs,
      Tendsto (fun e => error p (X s) s e w) pos0 (𝓝
        (Link.dyson4 w p p.BG (Y s) - Link.replaced p (Y s) s w))) ∧
    (∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e ≤ 1 →
      Tendsto (sampled (error p (X s) s e)) ends (𝓝 (released p X s e))) ∧
    (∀ E : ℝ → ℝ, (∀ᶠ s in pos0, 0<E s ∧ E s ≤ 1) →
      Tendsto (fun s => rate s (E s)) pos0 (𝓝 0) →
      (∀ w : ℝ → Cutoffs, Tendsto (fun s => error p (X s) s (E s) (w s)) pos0 (𝓝 0)) ∧
      Tendsto (fun s => released p X s (E s)) pos0 (𝓝 0)) ∧
    Tendsto (fun e => limUnder pos0 (fun s => released p X s e)) pos0 (𝓝 0) ∧
    Tendsto (fun s : ℝ => released p X s (s ^ ((1:ℝ)/24))) pos0 (𝓝 0) ∧
    (∀ w : Cutoffs, ∀ B : Mom, ∀ h : ℝ, ∀ hh : 0<h, K = change B h → let r := phys w hh
      Tendsto (fun t => Link.dyson4 r p p.BG (Y t) - Local.four p t (X 0) r r)
        pos0 (𝓝 (integralSum p B w 0 h + Link.complementary r p (X 0)))) ∧
    (∀ w : Cutoffs, ∀ h : ℝ, ∀ hh : 0<h, Tendsto (fun e => integralSum p K w e h)
      pos0 (𝓝 (orderedRest (phys w hh) p (change K h)))) ∧
    ∀ w : Cutoffs, ∀ e : ℝ, 0<e → Tendsto (fun h =>
      (integralSum p K w e h - (h:ℂ)^3 * leading p K w e)/(h:ℂ)^(9/2:ℂ)
        + profile p K (Trace.pos H 1) w e h) pos0 (𝓝 0) := by
  have b := physical H
  have t := fun E => simultaneous p H.lower H.upper X E b
  refine ⟨fun _ => product,?_,?_,t,iterated p H.lower H.upper X b,?_,
    fun w B _ hh => raw p B H w g pot hg hh,fun w _ hh => remove p H w hh,
    fun w _ he => expansion p H w he⟩
  · filter_upwards [data H,self_mem_nhdsWithin] with s u hs
    intro w
    rw [u.1]
    have f := u.2.1
    have j := u.2.2.2.1
    rw [u.1] at f j
    exact return_tree p H.lower H.upper g pot hg w (Y s) hs f j
  · filter_upwards [b,self_mem_nhdsWithin] with s u hs
    exact fun e he h => valid p X s hs e he h u.1 u.2.1 u.2.2 H.lower H.upper
  · exact (t _ ((diagonal_rate.1.eventually (Ioo_mem_nhdsGT one_pos)).mono
      fun _ u => ⟨u.1,u.2.le⟩) diagonal_rate.2).2
end MWZ.Tilt
