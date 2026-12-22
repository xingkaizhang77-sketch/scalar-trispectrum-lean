module
public import MWZ.EvenCheck
/-! A two-sided test on the unmodified physical samples and its connection to the signed waveform. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open Clock.Paper
variable {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r)
    (hp : 0<p.l) (hα : p.α≠0)
set_option maxHeartbeats 1200000
include hk hr kr hp
theorem scan (ha : a<0) (he : 0<e) (he' : e≤1) (v : ℝ) :
    let K := Geometry.quad k r 0
    Tendsto (fun t => readAt p a v (fun w => Sample.scan w p k r e) t - stripRead p K a e v t)
      Wedge.joint (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) v)) ∧
    ∀ D : Filter (ℝ × ℝ), D ≤ Wedge.joint → ∀ z : ℂ,
      (Tendsto (readAt p a v (fun w => Sample.scan w p k r e)) D
        (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) v + z)) ↔
       Tendsto (stripRead p K a e v) D (𝓝 z)) := by
  intro K
  obtain ⟨Y,G⟩ := Geometry.realizable hk hr
  have m := Common.sorted_quad hk hr kr
  have f (i : Fin 4) : 0<mag (K i) := by
    have u := Trace.pos G i i.isLt
    rw [m] at u
    exact u
  have i := Trace.aligned G
  have j := Surface.early G
  rw [m] at i j
  exact ⟨isolate_strip p (f 2) (f 3) i.1.1 j hp ha he he' (f 0) (f 1) v _
    (samples p hk hr e he),strip_test p (f 2) (f 3) i.1.1 j hp ha he he' (f 0) (f 1) v _
    (samples p hk hr e he)⟩

include hα
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    let K := Geometry.quad k r 0
    (∀ a e, a<0 → 0<e → e≤1 → ∀ v : ℝ,
      ∀ D : Filter (ℝ × ℝ), D ≤ Wedge.joint → ∀ z : ℂ,
        (Tendsto (readAt p a v (fun w => Sample.scan w p k r e)) D
          (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) v + z)) ↔
         Tendsto (stripRead p K a e v) D (𝓝 z))) ∧
    ∃ ρ : Path, Positive ρ ∧ (∃ H, Below ρ H) ∧
    ∀ H, Below ρ H →
      (∀ a e, a<0 → 0<e → e≤1 → ∀ i : Join.Labels,
        Tendsto (fun x => stripRead p K a e (freqAt p i) (H a e x,-x)) pos0 (𝓝 0)) ∧
      ∀ h : ℝ, 0<h → k ≤ r/h →
        Evaluates (result p k r H h) (Local.printedLocal p k (r/h) -
          (h:ℂ)^(9/2:ℂ) * released p K h) ∧
        (∀ s, 0<s → signal p k r H h s =
          (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ) -
            Trace.harmonics p (Span.change K h)) := by
  intro K
  obtain ⟨ρ,d,L,N⟩ := Wedge.paper p hk hr kr hp hα g pot hg
  refine ⟨fun _ _ ha he he' v => (scan p hk hr kr hp ha he he' v).2,
    ρ,d,L,fun H v => ⟨?_,fun x hx le => ((N H v).2 x hx le).2.2⟩⟩
  intro a e ha he he' i
  have f := ((scan p hk hr kr hp ha he he' (freqAt p i)).1.comp (tends d v ha he he'))
  have u := (N H v).1 a e ha he he' i
  simpa only [Function.comp_apply,Wedge.test,readAt,sub_sub_cancel,sub_self] using u.sub f

end MWZ.Even
