module
public import MWZ.JoinEarly
/-! Rescaling an actual integral with one late power, before any SK regrouping. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

lemma scale_at (he : 0<e) (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hh : 0<h) (hf : acceptable (phys w hh) (F h))
    (j : ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
      (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ a t, t ∈ box (back w h) n → F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    Switch.signed (phys w hh) (e/h) (index p.m (!u)) (F h) r =
      (h:ℂ)^(9/2:ℂ) * wave p q u h * closeEnd w (Tilt.aux e G) r (index p.m (!u)) e h := by
  let L := Δ (index p.m (!u))
  let B : Bool → Wave := fun _ => Bulk.power L
  have v (b : Bool) : ContinuousOn (B b) (Icc (h*(back w h).a) (h*(back w h).b)) := by
    rw [← start_eq w hh,past_eq]
    exact Mean.power (phys w hh) L
  have z := Mean.translate (back w h) p hh (!q) r (damp (e/h) (Tilt.aux (e/h) (F h)))
    (damp e (Tilt.aux e G)) B
    (by rw [Span.rescale]; exact Span.reg _ _ (Tilt.regular (div_pos he hh).le hf) _) v j
      (fun a t ht => damped hh (Tilt.scaled hh (k a t ht)))
  rw [Span.rescale, Tilt.tilt_aux (div_pos he hh).le] at z
  rw [← Spectrum.scaling p q u hh,mul_assoc]
  refine z.trans ?_
  congr 1
  rw [against,closeEnd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Split.moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [box_mem (back w h)] with t ht
  dsimp only [Mean.pull,B,L]
  rw [Mean.expand _ hh ((ht r (mem_univ _)).2.trans_lt (back w h).hb),mul_left_comm]
end MWZ.Join
