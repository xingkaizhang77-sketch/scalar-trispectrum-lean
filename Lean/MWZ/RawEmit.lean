module
public import MWZ.RawLimit
/-! A boundary current still at the actual final time h*b. The
right-hand moments are weighted at each individual vertex. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

def edgeAt (i j : Vec) (q : Bool) (h : ℝ) :=
  if hh : 0<h then diff p i j q (phys w hh) else (0:Block)
def load (i j : Vec) (u : Bool) (h : ℝ) :=
  deltaWeight p.m 1 u u * edgeAt w p i j q h true (index p.m u)

include hj in
lemma approach (eq : mag i = mag j) (u : Bool) :
    Tendsto (load w p q i j u) pos0 (𝓝 (Spectrum.left p hj q w.a u)) := by
  have a := (Flux.late p hj q true eq w.ha (Flux.index_sq u p)).comp (Mean.towards w.hb)
  apply (a.const_mul (deltaWeight p.m 1 u u)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have r := mem_Ioi.mp hh
  simp only [Function.comp_apply,load,edgeAt,dite_eq_left r,diff,
    Surface.identify p q true (Flux.index_sq u p),dite_eq_left (mul_neg_of_pos_of_neg r w.hb)]
  rfl

def attach (i j : Vec) (e : ℝ) (F : ℝ → Weight n) (r : Fin n) (h : ℝ) :=
  if hh : 0<h then against (phys w hh) (tilt (e/h) (F h)) r
    (Trace.emitted p (edgeAt w p i j q h)) else 0

lemma attach_eq (he : 0<e) (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hh : 0<h) (hf : acceptable (phys w hh) (F h)) (hg : acceptable (back w h) G)
    (j' : ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
      (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ a t, t ∈ box (back w h) n → F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    attach w p q i j e F r h = (h:ℂ)^(9/2:ℂ) * ∑ u : Bool, wave p q u h *
      (load w p q i j u h * closeEnd w (aux e G) r (index p.m (!u)) e h) := by
  let X := edgeAt w p i j q h
  let A := fun h => aux (e/h) (F h)
  let B := aux e G
  have hc : acceptable (phys w hh) (A h) := Tilt.regular (div_pos he hh).le hf
  have hd : acceptable (back w h) B := Tilt.regular he.le hg
  rw [attach,dite_eq_left hh,← tilt_aux (div_pos he hh).le,
    emit_pull w p q e _ r A B hh hc j' (fun a t ht => Tilt.scaled hh (k a t ht)),
    Trace.emit _ p r _ (Span.reg _ _ hd _),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Spectrum.rotate,← Flux.index_not]
  change Mean.dilation p h (!q) * (deltaWeight _ _ _ _ * (X true _ *
    (h:ℂ)^Δ (index p.m (!u))) * closeEnd w B r (index p.m (!u)) e h) = _
  unfold load
  dsimp only [X,B]
  linear_combination deltaWeight p.m 1 u u * edgeAt w p i j q h true (index p.m u) *
    closeEnd w (aux e G) r (index p.m (!u)) e h * Spectrum.scaling p q u hh
end MWZ.Common
