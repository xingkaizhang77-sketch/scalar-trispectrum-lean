module
public import MWZ.RawAttach
/-! Uniform control of the finite edge against each signed,
regulated moment of the second pair. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

def contribution (i j : Vec) (e : ℝ) (k l : Vec) : Tag → ℝ → ℂ
  | .inl x => attach w p q i j e
      (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x) 0
  | .inr (false,y) => attach w p q i j e
      (fun h => Split.mixed p (Mean.up h k) (Mean.up h l) (!q) y) 0
  | .inr (true,y) => attach w p q i j e
      (fun h => Split.mixed p (Mean.up h l) (Mean.up h k) (!q) y) 0

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
include hk hl in
theorem one_tag (he : 0<e) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun h : ℝ => contribution w p q i j e k l z h /
       (h:ℂ)^(9/2:ℂ) - ∑ u : Bool, wave p q u h *
         (Spectrum.left p hj q w.a u * Tilt.osc w p q e k l u z)) (𝓝[>] 0) (𝓝 0) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    attached w p hj q he eq 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ hh => mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (fun _ => mix_reg _ p s t ht (!q) y) (mixed_growth p ht hs (!q) y)
      (fun _ hh u => Mean.two _ hh (Span.ordered w hh u))
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t'
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb)
        ((v 1 (mem_univ _)).2.trans_lt (back w _).hb))
  rcases z with x|⟨_|_,y⟩
  · exact attached w p hj q he eq 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun _ _ => direct_reg _ p _ _ _ _)
      (fun _ => direct_reg _ p _ _ _ _) (direct_growth p hl hk (!q) x)
      (fun _ hh u f _ => Mean.one _ hh (Span.ordered w hh u) f)
      (fun _ hh a t v => Mean.direct p hh hk hl (!q) x a t
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb))
  · exact m hk hl y
  · exact m hl hk y

end MWZ.Common
