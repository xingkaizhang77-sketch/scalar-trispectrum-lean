module
public import MWZ.TieTail
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Apply the identities to all seven choices of the other vertex, including both hard-leg assignments. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) {δ h : ℝ} (hd : 0<δ)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
variable {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (z : Order.Tag)

def rest (b δ : ℝ) (s t : Vec) :=
  Tilt.sumEnd p q s t (fun _ G j =>
    remainder p k l q b δ G j + pairEnd p hl eq q b δ G j)

def side (p : Model) (q i : Bool) (b δ : ℝ) (s t : Vec) :=
  Tilt.sumEnd p q s t (fun _ => OpenEnd.right b δ (index p.m (!i)))

include hd hs ht in
lemma split_tag :
    Tilt.sumEnd p q s t (fun _ G j => ∑ x,
      orderedDirect p W.b δ (Split.direct p k l q x) G j) z +
    Tilt.sumEnd p q s t (fun _ G j => pairEnd p hl eq q W.b δ G j) z =
      rest p hl eq q W.b δ s t z + Tilt.plain W p q (mag l) δ s t z +
      ∑ i : Bool, upper p q l W.b i * side p q i W.b δ s t z := by
  have g {n : ℕ} {G : Weight n} (j : Fin n)
      (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) :
      (∑ x, orderedDirect p W.b δ (Split.direct p k l q x) G j) +
        pairEnd p hl eq q W.b δ G j =
      (remainder p k l q W.b δ G j + pairEnd p hl eq q W.b δ G j) +
        Tilt.first W p q (mag l) δ G j +
        ∑ i : Bool, upper p q l W.b i * OpenEnd.right W.b δ (index p.m (!i)) G j := by
    rw [row hd hg u j p hl eq q W]
    abel
  rcases z with x|⟨_|_,y⟩
  · exact g 0 (fun X => direct_reg X p _ _ _ _) (direct_growth p ht hs (!q) x)
  · exact g 0 (fun X => mix_reg X p _ _ ht _ _) (mixed_growth p ht hs (!q) y)
  · exact g 0 (fun X => mix_reg X p _ _ hs _ _) (mixed_growth p hs ht (!q) y)

include hd hs ht in
lemma after :
    Tendsto (fun h : ℝ => rest p hl eq q (h*W.b) (δ/h) (Mean.up h s) (Mean.up h t) z /
      (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    last_small W.hb hd p hl eq q 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ => mix_reg _ p s t ht (!q) y) (mixed_growth p ht hs (!q) y)
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t' (v 0) (v 1))
  rcases z with x|⟨_|_,y⟩
  · exact last_small W.hb hd p hl eq q 0 (fun h => Split.direct p (Mean.up h s) (Mean.up h t) (!q) x)
      (Split.direct p s t (!q) x) (fun _ => direct_reg _ p _ _ _ _) (direct_growth p ht hs (!q) x)
      (fun _ hh a t' v => Mean.direct p hh hs ht (!q) x a t' (v 0))
  · exact m hs ht y
  · exact m ht hs y

include hs ht in
lemma both (i : Bool) (r : ℝ) (hh : 0<h) :
    Tilt.plain (Span.phys W hh) p q r (δ/h) (Mean.up h s) (Mean.up h t) z =
       (h:ℂ)^3 * Tilt.plain W p q r δ s t z ∧
    side p q i (h*W.b) (δ/h) (Mean.up h s) (Mean.up h t) z =
      Join.normPhase p q i h * Tilt.osc W p q δ s t i z := by
  have g {n : ℕ} {F G : Weight n} (j : Fin n) (d : Scaled p q h F G) :=
    And.intro (first (δ:=δ) p q j hh d W r) (second (δ:=δ) p q i j hh d W)
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    g (F:=Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y) (G:=Split.mixed p s t (!q) y)
      0 (fun a t' v => Mean.mixed p hh hs ht (!q) y a t' (v 0) (v 1))
  rcases z with x|⟨_|_,y⟩
  · exact g (F:=Split.direct p (Mean.up h s) (Mean.up h t) (!q) x)
      (G:=Split.direct p s t (!q) x) 0 (fun a t' v => Mean.direct p hh hs ht (!q) x a t' (v 0))
  · exact m hs ht y
  · exact m ht hs y

end MWZ.Tie

