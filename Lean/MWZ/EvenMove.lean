module
public import MWZ.EvenRows
/-! An exact change of scale in the remaining ordered term. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
lemma change_row (eq : mag i = mag j) (he : 0<e) (hh : 0<h) (hw : w.a ≤ h*w.b)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ h : ℝ, ∀ hh : 0<h, acceptable (phys w hh) (F h))
    (hg : ∀ w, acceptable w G)
    (j' : ∀ h : ℝ, ∀ hh : 0<h, w.a ≤ h*w.b →
      ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
        (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
          ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ h : ℝ, 0<h → ∀ a t, t ∈ box (back w h) n →
      F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    (against (phys w hh) (Tilt.tilt (e/h) (F h)) r (Trace.residual p hi hj q (phys w hh)) -
      (h:ℂ)^3 * against (back w h) (Tilt.tilt e G) r (Mean.plain p q (mag j))) / (h:ℂ)^(9/2:ℂ) =
    Mean.cycle p q h * against (back w h) (Tilt.tilt e G) r (Mean.normalized w p hi hj q w.ha h) := by
  have a := pull w p hi hj q eq e r (fun m => Tilt.aux (e/m) (F m)) (Tilt.aux e G) hh
    (Tilt.regular (div_pos he hh).le (hf h hh)) (j' h hh hw)
    (fun s y hy => Tilt.scaled hh (k h hh s y hy))
  simp only [Span.physical,dite_eq_left hh,Tilt.tilt_aux he.le,Tilt.tilt_aux (div_pos he hh).le] at a
  have v := Mean.separate (back w h) p hi hj q w.ha eq hh (start_eq w hh).le r
    (Common.regular _ e (hg _))
  rw [Span.same] at v
  rw [a,v,← Span.combine p q hh,sub_self,zero_div,zero_add]

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
def cubic (k l : Vec) (m e h : ℝ) (z : Tag) :=
  Tilt.sumEnd p q k l (fun _ G r => against (back w h) (Tilt.tilt e G) r (Mean.plain p q m)) z
def low (k l : Vec) (e h : ℝ) (z : Tag) :=
  Tilt.sumEnd p q k l (fun _ G r => against (back w h) (Tilt.tilt e G) r
      (Mean.normalized w p hi hj q w.ha h)) z

include hk hl in
lemma change_tag (eq : mag i = mag j) (he : 0<e) (hh : 0<h) (hw : w.a ≤ h*w.b) (z : Tag) :
    (Tilt.sumEnd p q (Mean.up h k) (Mean.up h l)
      (fun _ G r => against (phys w hh) (Tilt.tilt (e/h) G) r
        (Trace.residual p hi hj q (phys w hh))) z - (h:ℂ)^3 * cubic w p q k l (mag j) e h z) /
        (h:ℂ)^(9/2:ℂ) = Mean.cycle p q h * low w p q hi hj k l e h z := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    change_row w p q hi hj eq he hh hw 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ hh => mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (fun _ => mix_reg _ p _ _ ht _ _)
      (fun _ hh u => Mean.two _ hh (Span.ordered w hh u))
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t'
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb)
        ((v 1 (mem_univ _)).2.trans_lt (back w _).hb))
  rcases z with x|⟨_|_,y⟩
  · exact change_row w p q hi hj eq he hh hw 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun _ _ => direct_reg _ p _ _ _ _)
      (fun _ => direct_reg _ p _ _ _ _)
      (fun _ hh u f _ => Mean.one _ hh (Span.ordered w hh u) f)
      (fun _ hh a t v => Mean.direct p hh hk hl (!q) x a t
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb))
  · exact m hk hl y
  · exact m hl hk y




end MWZ.Even
