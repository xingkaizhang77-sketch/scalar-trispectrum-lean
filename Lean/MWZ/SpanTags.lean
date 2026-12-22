module
public import MWZ.SpanRatio
/-! The three direct assignments and both placements of both mixings. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  (q : Bool) {e : ℝ}

def moved (e : ℝ) (k l : Vec) : Tag → ℝ → ℂ
  | .inl x => physical w p hi hj q e
      (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x) 0
  | .inr (false,y) => physical w p hi hj q e
      (fun h => Split.mixed p (Mean.up h k) (Mean.up h l) (!q) y) 0
  | .inr (true,y) => physical w p hi hj q e
      (fun h => Split.mixed p (Mean.up h l) (Mean.up h k) (!q) y) 0

def main (e : ℝ) (k l : Vec) : Tag → ℂ
  | .inl x => leadingAt w p (mag j) q e (Split.direct p k l (!q) x) 0
  | .inr (false,y) => leadingAt w p (mag j) q e (Split.mixed p k l (!q) y) 0
  | .inr (true,y) => leadingAt w p (mag j) q e (Split.mixed p l k (!q) y) 0

variable {k l : Vec} (hk : 0 < mag k) (hl : 0 < mag l)
include hk hl in
theorem each (he : 0<e) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun h : ℝ => (moved w p hi hj q e k l z h -
      (h:ℂ)^3 * main w p (j := j) q e k l z)/(h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    ratio w p hi hj q he eq 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun a => mix_reg a p s t ht (!q) y)
      (mixed_bound p (!q) hs ht w.hb y)
      (fun h hh u => pull w p hi hj q eq e 0 _ _ hh
        (mix_reg _ p _ _ (Mean.pos hh ht) _ _) (Mean.two _ hh (ordered w hh u))
        (fun a t' v => Mean.mixed p hh hs ht (!q) y a t'
          ((v 0 (mem_univ _)).2.trans_lt (back w h).hb)
          ((v 1 (mem_univ _)).2.trans_lt (back w h).hb)))
  rcases z with x|⟨_|_,y⟩
  · refine ratio w p hi hj q he eq 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun a => direct_reg a p k l (!q) x)
      (direct_bound p (!q) hk hl w.hb x) ?_
    intro h hh u
    exact pull w p hi hj q eq e 0 _ _ hh (direct_reg _ p _ _ _ _)
      (fun f _ => Mean.one _ hh (ordered w hh u) f) (fun a t v =>
        Mean.direct p hh hk hl (!q) x a t ((v 0 (mem_univ _)).2.trans_lt (back w h).hb))
  · exact m hk hl y
  · exact m hl hk y

lemma no_damping {n : ℕ} (G : Weight n) : damp 0 G = G := by
  funext a y
  simp [damp,InIn.damping]

lemma at_one (k l : Vec) (z : Tag) :
    moved w p hi hj q 0 k l z 1 =
      outsideTag w p k l (!q) z (Trace.residual p hi hj q w) := by
  have u (v : Vec) : Mean.up 1 v = v := by funext i;simp [Mean.up]
  have c : phys w one_pos = w := by simp [phys,restrictTo]
  rcases z with x|⟨_|_,y⟩ <;> simp only [moved,physical,dite_eq_left one_pos,c,zero_div,
    no_damping,u,outsideTag]
end MWZ.Span
