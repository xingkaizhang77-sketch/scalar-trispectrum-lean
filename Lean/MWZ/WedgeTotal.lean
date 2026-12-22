module
public import MWZ.WedgeSamples
/-! Reconstruct the finite-mass signed waveform along a nonempty class of moving physical windows and compare the two subtraction conventions. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open Clock.Paper
variable {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r)
    (hp : 0<p.l) (hα : p.α≠0)

lemma read_value (H : Path) {z : ℂ} (g : Evaluates (result p k r H h) z) :
    value p k r H h = z := by
  obtain ⟨f,a,b⟩ := g
  apply Tendsto.limUnder_eq
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (a e he).limUnder_eq.symm

lemma transport {B K : Mom} {ρ : Path} (i : 0<mag (B 0)) (j : 0<mag (B 1))
    (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (m : B = K) :
    Controls p (fun d w => remaining w p B i j d) ρ →
    Controls p (fun d w => remaining w p K hi hj d) ρ := by
  subst B
  exact id

set_option maxHeartbeats 1600000
include hk hr kr hp hα
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    let K := Geometry.quad k r 0
    ∃ ρ : Path, Positive ρ ∧ (∃ H, Below ρ H) ∧
    ∀ H, Below ρ H →
      (∀ a e, a<0 → 0<e → e≤1 → ∀ i : Join.Labels,
        Tendsto (test p (fun d w => Sample.scan w p k r d) H e a (freqAt p i)) pos0
          (𝓝 (group p (coeff p K e (frozen p K a)) (freqAt p i)))) ∧
      ∀ h : ℝ, 0<h → k ≤ r/h →
        Evaluates (observe p (subtracted p K) h) (Local.printedLocal p k (r/h)) ∧
        Evaluates (observe p (transfer p K) h) ((h:ℂ)^(9/2:ℂ) * released p K h) ∧
        Evaluates (result p k r H h) (Local.printedLocal p k (r/h) -
          (h:ℂ)^(9/2:ℂ) * released p K h) ∧
        (∀ s, 0<s → signal p k r H h s =
          (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ) -
            Trace.harmonics p (Span.change K h)) := by
  intro K
  obtain ⟨Y,G⟩ := Geometry.realizable hk hr
  have m := Common.sorted_quad hk hr kr
  have f (i : Fin 4) : 0<mag (K i) := by
    have u := Trace.pos G i i.isLt
    rw [m] at u
    exact u
  obtain ⟨_,a,_,b⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  have t : mag (K 1) = k := a
  have y : mag (K 3) = r := b
  have i := Trace.aligned G
  have j := Surface.early G
  rw [m] at i j
  obtain ⟨ρ,z,c⟩ := envelope p G hp
  have u : Controls p (fun d w => remaining w p K (f 0) (f 1) d) ρ := by
    exact transport p (Trace.pos G 0) (Trace.pos G 1) (f 0) (f 1) m c
  refine ⟨ρ,z,exists_path z,fun H hH => ⟨?_,?_⟩⟩
  · intro a e ha he he' n
    exact convergence p (f 0) (f 1) (f 2) (f 3) i.1.1 j hp ha he he' z hH u _
      (samples p hk hr e he) n
  intro x hx le
  have l : mag (K 1) ≤ mag (K 3)/x := by rw [t,y]; exact le
  have g₁ := separate_arms p K (f 1) (f 2) (f 3) i.1.1 j i.1.2 i.2 hp hα hx l
  have g₂ := contrast p K (f 1) (f 2) (f 3) i.1.1 i.1.2 i.2 hp x
  have g₃ := average p K (f 0) (f 1) (f 2) (f 3) i.1.1 j hp i.1.2 i.2 z hH u _
    (samples p hk hr) hα hx l
  rw [t,y] at g₁ g₃
  refine ⟨g₁,g₂,g₃,fun s hs => ?_⟩
  have h₀ := Replay.evaluate p (Sample.wave p g pot hg hp hα hk hr kr hx le)
  rw [← Replay.combined p g pot hg hp hα hk hr kr hx le hs,signal,Replay.signal,h₀,
    read_value p H g₃]

end MWZ.Wedge
