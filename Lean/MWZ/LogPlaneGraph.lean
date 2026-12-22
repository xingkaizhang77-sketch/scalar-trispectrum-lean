module
public import MWZ.LogPlaneNode
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Full contour integrals, with the same ordering of the 98 monomials as the original sample. No endpoint evaluation is used to define these integrals. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window MWZ.Window.Split
variable {w : Cutoffs} (g : Path w) (p : Model) (k : Mom) (s e δ : ℝ) (q : Bool)
def rates := (Sample.first e δ (flipAt k), Sample.last e δ (flipAt k))
def graph : Pick → ℂ
  | .a x y => ∑ a : Signs 2, ∫ t : Times 2, twoBody g (a 0) (a 1) s p.m
      (pair p (a 0) (rates k e δ).1 q (k 0) (k 1) x)
      (pair p (a 1) (rates k e δ).2 (!q) (k 2) (k 3) y) (t 0) (t 1) ∂base (window w) 2
  | .b x y => ∑ a : Signs 3, ∫ t, threeBody g (a 0) (a 1) (a 2) s p.m (mag (k 3))
      (pair p (a 0) (rates k e δ).1 q (k 0) (k 1) x)
      (center p (a 1) (rates k e δ).2 (k 2))
      (mix p (a 2) (rates k e δ).2 (!q) (k 3) y) t ∂base (window w) 3
  | .c x y false => ∑ a : Signs 4, ∫ t, fourBody g (a 0) (a 1) (a 2) (a 3)
      s p.m (mag (k 1)) (mag (k 3))
      (center p (a 0) (rates k e δ).1 (k 0)) (center p (a 1) (rates k e δ).2 (k 2))
      (mix p (a 2) (rates k e δ).1 q (k 1) x) (mix p (a 3) (rates k e δ).2 (!q) (k 3) y)
      t ∂base (window w) 4
  | _ => 0

def channel (S : List Item) :=
  (S.map fun i => graph g p (i.reroute k) s e δ i.q i.d).sum
def sameEnds (G : Path w) := ∀ a, endpoints w g a = endpoints w G a

lemma deform (hw : w.a ≤ w.b) (G : Path w) (he : sameEnds g G) (i : Pick) :
    graph g p k s e δ q i = graph G p k s e δ q i := by
  cases i with
  | a x y =>
    simp only [graph]
    apply Finset.sum_congr rfl
    intro a _
    rw [two_eval g _ _ _ _ _ _ hw,two_eval G _ _ _ _ _ _ hw,he,he]
  | b x y =>
    simp only [graph]
    apply Finset.sum_congr rfl
    intro a _
    rw [three_eval g _ _ _ _ _ _ _ _ _ hw,three_eval G _ _ _ _ _ _ _ _ _ hw,he,he,he]
  | c x y j =>
    cases j
    · simp only [graph]
      apply Finset.sum_congr rfl
      intro a _
      rw [four_eval g _ _ _ _ _ _ _ _ _ _ _ _ hw,four_eval G _ _ _ _ _ _ _ _ _ _ _ _ hw,
        he,he,he,he]
    · rfl
  | _ => rfl

lemma deform_channel (hw : w.a ≤ w.b) (G : Path w) (he : sameEnds g G) (S : List Item) :
    channel g p k s e δ S = channel G p k s e δ S := by
  unfold channel
  congr 1
  apply List.map_congr_left
  exact fun i _ => deform g p (i.reroute k) s e δ i.q hw G he i.d
end MWZ.LogPlane
