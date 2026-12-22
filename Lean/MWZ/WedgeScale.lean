module
public import MWZ.Replay
/-! Exact homogeneity before taking either the future or hard-scale limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
lemma later (he : 0<e) (hh : 0<h) (hw : w.a ≤ h*w.b)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ h : ℝ, ∀ hh : 0<h, acceptable (phys w hh) (F h))
    (j' : ∀ h : ℝ, ∀ hh : 0<h, w.a ≤ h*w.b →
      ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
        (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
          ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ h : ℝ, 0<h → ∀ a t, t ∈ box (back w h) n →
      F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    Switch.signed (phys w hh) (e/h) (index p.m (!u)) (F h) r / Join.normPhase p q u h =
        Switch.signed (back w h) e (index p.m (!u)) G r := by
  rw [Join.scale_at w p q u he r F G hh (hf h hh) (j' h hh hw) (k h hh),
    ← Join.normPhase,mul_div_cancel_left₀ _ (Join.nz p q u hh),
    Spectrum.closeEnd,Tilt.tilt_aux he.le]
  rfl

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)

include hk hl in
lemma scale (he : 0<e) (hh : 0<h) (hw : w.a ≤ h*w.b) :
    Switch.fold (phys w hh) p (e/h) (Mean.up h k) (Mean.up h l) (!q) (!u) /
        Join.normPhase p q u h = Switch.fold (back w h) p e k l (!q) (!u) := by
  simp only [Switch.fold,Bool.not_not,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    later w p q u he hh hw 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ hh => mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (fun _ hh u => Mean.two _ hh (Span.ordered w hh u))
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t'
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb)
        ((v 1 (mem_univ _)).2.trans_lt (back w _).hb))
  rcases z with x|⟨_|_,y⟩
  · exact later w p q u he hh hw 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun _ _ => direct_reg _ p _ _ _ _)
      (fun _ hh u f _ => Mean.one _ hh (Span.ordered w hh u) f)
      (fun _ hh a t v => Mean.direct p hh hk hl (!q) x a t
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb))
  · exact m hk hl y
  · exact m hl hk y



end MWZ.Wedge
