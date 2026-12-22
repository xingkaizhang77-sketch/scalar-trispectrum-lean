module
public import MWZ.JoinScale
/-! Keep the oscillatory phases outside the limit, for all seven later integrals. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

def normPhase (h : ℝ) := (h:ℂ)^(9/2:ℂ) * wave p q u h

lemma nz (hh : 0<h) : normPhase p q u h ≠ 0 := by
  apply mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne')))
  exact norm_pos_iff.mp (by rw [Spectrum.unit p q u hh];norm_num)

open MWZ.Tilt (second osc)
lemma later (he : 0<e)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ h : ℝ, ∀ hh : 0<h, acceptable (phys w hh) (F h))
    (hg : ∀ w, acceptable w G) (bnd : ∀ a, Uniform (G a))
    (j' : ∀ h : ℝ, ∀ hh : 0<h, w.a ≤ h*w.b →
      ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
        (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
          ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ h : ℝ, 0<h → ∀ a t, t ∈ box (back w h) n →
      F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    Tendsto (fun h : ℝ => if hh : 0<h then
      Switch.signed (phys w hh) (e/h) (index p.m (!u)) (F h) r / normPhase p q u h else 0)
      pos0 (𝓝 (second w e (index p.m (!u)) G r)) := by
  apply (Tilt.moment w he (index p.m (!u)) r hg bnd).congr'
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually
    (Ioo_mem_nhdsLT w.ha)] with h hh t
  have hp := mem_Ioi.mp hh
  rw [dite_eq_left hp,scale_at w p q u he r F G hp (hf h hp) (j' h hp t.1.le) (k h hp),
    ← normPhase,mul_div_cancel_left₀ _ (nz p q u hp)]

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)

include hk hl in
lemma right_tag (he : 0<e) (z : Tag) :
    Tendsto (fun h : ℝ => if hh : 0<h then
      Tilt.sumEnd p q (Mean.up h k) (Mean.up h l)
        (fun _ => Switch.signed (phys w hh) (e/h) (index p.m (!u))) z /
          normPhase p q u h else 0) pos0 (𝓝 (osc w p q e k l u z)) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    later w p q u he 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ hh => mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (fun _ => mix_reg _ p s t ht (!q) y) (mixed_growth p ht hs (!q) y)
      (fun _ hh u => Mean.two _ hh (Span.ordered w hh u))
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t'
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb)
        ((v 1 (mem_univ _)).2.trans_lt (back w _).hb))
  rcases z with x|⟨_|_,y⟩
  · exact later w p q u he 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun _ _ => direct_reg _ p _ _ _ _)
      (fun _ => direct_reg _ p _ _ _ _) (direct_growth p hl hk (!q) x)
      (fun _ hh u f _ => Mean.one _ hh (Span.ordered w hh u) f)
      (fun _ hh a t v => Mean.direct p hh hk hl (!q) x a t
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb))
  · exact m hk hl y
  · exact m hl hk y


def right (e : ℝ) (k l : Vec) := ∑ z, osc w p q e k l u z

include hk hl in
lemma right_limit (he : 0<e) :
    Tendsto (fun h : ℝ => if hh : 0<h then
      Switch.fold (phys w hh) p (e/h) (Mean.up h k) (Mean.up h l) (!q) (!u) /
        normPhase p q u h else 0) pos0 (𝓝 (right w p q u e k l)) := by
  apply (tendsto_finsetSum Finset.univ fun z _ => right_tag w p q u hk hl he z).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [dite_eq_left (mem_Ioi.mp hh),Switch.fold,Bool.not_not,Finset.sum_div]
end MWZ.Join
