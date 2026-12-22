module
public import MWZ.SpectrumWindow
/-! Place the entire ordered integrand against the later half.
The oscillating power follows from the massive mode and chemical phase. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Moving
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {h : ℝ}

def wave (p : Model) (q u : Bool) (h : ℝ) :=
  (h:ℂ)^ix (Split.freq p (!q) + index p.m (!u))

lemma unit (u : Bool) (hh : 0<h) : ‖wave p q u h‖ = 1 := by
  rw [wave,norm_cpow_eq_rpow_re_of_pos hh]
  simp [ix]

lemma scaling (u : Bool) (hh : 0<h) :
    Mean.dilation p h (!q) * (h:ℂ)^Δ (index p.m (!u)) = (h:ℂ)^(9/2:ℂ) * wave p q u h := by
  have g := ofReal_ne_zero.mpr hh.ne'
  rw [Mean.dilation,wave,← cpow_natCast,← cpow_add _ _ g,← cpow_add _ _ g,← cpow_add _ _ g]
  congr 1
  unfold Δ ix
  push_cast
  ring

def rotate (h : ℝ) (X : Block) : Block :=
  fun b v => X b v * (h:ℂ)^Δ (-v)

lemma shift (X : Block) (hh : 0<h) (b : Bool) {t : ℝ} (ht : t < 0) :
    Mean.pull h (Trace.emitted p X) b t = Trace.emitted p (rotate h X) b t := by
  simp only [Mean.pull,Trace.emitted,rotate,Mean.expand _ hh ht,Flux.index_not]
  exact Finset.sum_congr rfl fun u _ => by ring

def orderedArm (i j : Vec) (e : ℝ) (F : ℝ → Weight n) (r : Fin n) (h : ℝ) :=
  if hh : 0<h then ∑ x, against (phys w hh) (damp (e/h) (F h)) r (clean (phys w hh) p i j q x)
  else 0

def left (a : ℝ) (u : Bool) :=
  deltaWeight p.m 1 u u * Flux.atStart p hj q a true (index p.m u)

lemma emit_pull (e : ℝ) (X : Block) (r : Fin n) (F : ℝ → Weight n) (G : Weight n) (hh : 0<h)
    (hf : acceptable (phys w hh) (F h))
    (j : ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
      (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ a t, t ∈ box (back w h) n → F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    against (phys w hh) (damp (e/h) (F h)) r (Trace.emitted p X) =
      Mean.dilation p h (!q) * against (back w h) (damp e G) r (Trace.emitted p (rotate h X)) := by
  have v (b : Bool) : ContinuousOn (Trace.emitted p X b) (Icc (h*(back w h).a) (h*(back w h).b)) := by
    rw [← start_eq w hh,past_eq]
    unfold Trace.emitted
    simp only [Fintype.sum_bool]
    exact ((Mean.power (phys w hh) _).const_mul _).add ((Mean.power (phys w hh) _).const_mul _)
  have z := Mean.translate (back w h) p hh (!q) r (damp (e/h) (F h)) (damp e G) _ 
    (by rw [rescale];exact reg _ _ hf _) v j (fun a t ht => damped hh (k a t ht))
  rw [rescale] at z
  rw [z]
  congr 1
  unfold against
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [box_mem (back w h)] with y hy
  rw [shift p X hh _ ((hy r (mem_univ _)).2.trans_lt (back w h).hb)]

lemma isolate (e : ℝ) (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hh : 0<h) (eq : mag i = mag j)
    (hf : acceptable (phys w hh) (F h)) (hg : acceptable (back w h) G)
    (j' : ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
      (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ a t, t ∈ box (back w h) n → F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    orderedArm w p q i j e F r h =
      physical w p hi hj q e F r h - (h:ℂ)^(9/2:ℂ) *
        ∑ u : Bool, wave p q u h * (left p hj q w.a u * closeEnd w G r (index p.m (!u)) e h) := by
  rw [orderedArm,Span.physical,dite_eq_left hh,dite_eq_left hh,
    Trace.distribute _ p hi hj q r (reg _ _ hf _) eq,emit_pull w p q e _ r F G hh hf j' k,
    Trace.emit _ p r _ (reg _ _ hg _),Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [rotate,← Flux.index_not]
  change Mean.dilation p h (!q) * (deltaWeight _ _ _ _ * (Flux.atStart p hj q w.a true _ *
    (h:ℂ)^Δ (index p.m (!u))) * closeEnd w G r (index p.m (!u)) e h) = _
  unfold left
  linear_combination deltaWeight p.m 1 u u * Flux.atStart p hj q w.a true (index p.m u) *
    closeEnd w G r (index p.m (!u)) e h * scaling p q u hh
end MWZ.Spectrum
