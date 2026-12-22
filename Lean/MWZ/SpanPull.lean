module
public import MWZ.SpanTest
/-! Transport the damped integral in conformal time. The original
coupled pair has one and the same contour end for both vertices. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  (q : Bool) {n : ℕ} {e h : ℝ}

lemma damped (hh : 0<h) {F G : Weight n} {z : ℂ} {a : Signs n} {t : Times n}
    (u : F a (Mean.stretch h t) = z * G a t) :
    damp (e/h) F a (Mean.stretch h t) = z * damp e G a t := by
  have j : ‖Mean.stretch h t‖ = h*‖t‖ := by
    change ‖h • t‖ = h*‖t‖
    rw [norm_smul,Real.norm_of_nonneg hh.le]
  have s : damping (e/h) (h*‖t‖) = damping e ‖t‖ := by
    unfold damping
    simp only [ofReal_div,ofReal_mul,neg_mul]
    rw [← mul_assoc,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hh.ne')]
  rw [damp,j,s,u,damp,mul_left_comm]

def phys (w : Cutoffs) {h : ℝ} (hh : 0<h) :=
  restrictTo w.a (h*w.b) w.ha (mul_neg_of_pos_of_neg hh w.hb)

lemma rescale (hh : 0<h) : Mean.resize (back w h) hh = phys w hh := by
  unfold Mean.resize phys restrictTo
  simp only [← start_eq w hh,past_eq]

lemma ordered (hh : 0<h) (u : w.a ≤ h*w.b) : (back w h).a ≤ (back w h).b := by
  rw [past_eq,back,dite_eq_left hh]
  exact (div_le_iff₀' hh).mpr u

def physical (e : ℝ) (F : ℝ → Weight n) (r : Fin n) (h : ℝ) :=
  if hh : 0<h then against (phys w hh) (damp (e/h) (F h)) r
    (Trace.residual p hi hj q (phys w hh)) else 0

lemma pull (eq : mag i = mag j) (e : ℝ)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n) (hh : 0<h)
    (hf : acceptable (phys w hh) (F h))
    (j : ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
      (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ a t, t ∈ box (back w h) n → F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    physical w p hi hj q e F r h = Mean.dilation p h (!q) *
      against (back w h) (damp e G) r (Mean.zoom (back w h) p hi hj q w.ha h) := by
  let B := Trace.residual p hi hj q (phys w hh)
  have v (b : Bool) : ContinuousOn (B b) (Icc (h*(back w h).a) (h*(back w h).b)) := by
    rw [← start_eq w hh,past_eq]
    exact Mean.residual_cont (phys w hh) p hi hj q b eq
  have z := Mean.translate (back w h) p hh (!q) r (damp (e/h) (F h)) (damp e G) B
    (by rw [rescale];exact reg _ _ hf _) v j (fun a t ht => damped hh (k a t ht))
  rw [rescale] at z
  rw [physical,dite_eq_left hh]
  have y : Mean.pull h B = Mean.zoom (back w h) p hi hj q w.ha h := by
    funext b t
    rw [Mean.zoom,past_eq]
    rfl
  rw [← y]
  exact z
end MWZ.Span
