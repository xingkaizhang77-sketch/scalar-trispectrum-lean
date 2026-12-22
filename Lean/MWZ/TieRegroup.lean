module
public import MWZ.TieTags
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Transfer the upper endpoint with its actual branch weight exactly once. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
section Single
variable (W : Cutoffs) {δ h : ℝ} (hd : 0<δ)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
variable {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (z : Order.Tag)

lemma packet (i : Bool) :
    Join.packet p i (shifted p hl eq q W.b) =
    Join.packet p i (directBlock p q W.b k l) + upper p q l W.b i +
    Join.packet p i (mixedBlock p hl eq q W.b) := by
  have e : upper p q l W.b i = Join.packet p i (Common.ctOnly p l q W) :=
    (Join.contact W p q i l).symm
  rw [e]
  simp only [Join.packet,shifted,mul_add,Finset.sum_add_distrib]
  rfl

include hs ht in
lemma shifted_right (i : Bool) (hh : 0<h) :
    latter p (!q) (!i) (h*W.b) (δ/h) (Mean.up h s) (Mean.up h t) =
    Join.normPhase p q i h * Join.right W p q i δ s t := by
  simp only [latter,Bool.not_not,Join.right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (both W (δ:=δ) p q hs ht z i 0 hh).2

include hd hs ht in
theorem ordered (hh : 0<h) :
    (∑ z, Tilt.sumEnd p q (Mean.up h s) (Mean.up h t) (fun _ G j => ∑ x,
      orderedDirect p (h*W.b) (δ/h) (Split.direct p k l q x) G j) z) +
    (∑ z, Tilt.sumEnd p q (Mean.up h s) (Mean.up h t) (fun _ G j =>
      pairEnd p hl eq q (h*W.b) (δ/h) G j) z) =
    (∑ z, rest p hl eq q (h*W.b) (δ/h) (Mean.up h s) (Mean.up h t) z) +
    (h:ℂ)^3 * (∑ z, Tilt.plain W p q (mag l) δ s t z) +
    ∑ i : Bool, upper p q l (h*W.b) i *
      latter p (!q) (!i) (h*W.b) (δ/h) (Mean.up h s) (Mean.up h t) := by
  have t₁ (z : Order.Tag) := split_tag (Span.phys W hh) (div_pos hd hh) p hl eq q
    (Mean.pos hh hs) (Mean.pos hh ht) z
  have t₂ (z : Order.Tag) := (both W (δ:=δ) p q hs ht z true (mag l) hh).1
  simp only [t₂,show (Span.phys W hh).b=h*W.b from rfl] at t₁
  rw [← Finset.sum_add_distrib]
  simp only [t₁, Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [latter,Bool.not_not,side,Finset.mul_sum]


end Single
section Full
variable (W : Cutoffs) (p : Model) (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0)=mag (K 1))
    (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ h : ℝ} (hd : 0<δ) (hh : 0<h)

def error (δ h : ℝ) :=
  ∑ q : Bool, ∑ z : Order.Tag, rest p hl eq q (h*W.b) (δ/h)
    (Mean.up h (K 2)) (Mean.up h (K 3)) z

def pieces (δ h : ℝ) :=
  ∑ q : Bool, ∑ i : Bool, Join.packet p i (shifted p hl eq q (h*W.b)) *
    latter p (!q) (!i) (h*W.b) (δ/h) (Mean.up h (K 2)) (Mean.up h (K 3))

include hd hh hm hn in
theorem exact_all :
    OpenEnd.result p (Span.change K h) hl eq (h*W.b) (δ/h) =
    pieces W p K hl eq δ h + error W p K hl eq δ h + (h:ℂ)^3 * Tilt.leading p K W δ := by
  have change0 : Span.change K h 0 = K 0 := rfl
  have change1 : Span.change K h 1 = K 1 := rfl
  have change2 : Span.change K h 2 = Mean.up h (K 2) := rfl
  have change3 : Span.change K h 3 = Mean.up h (K 3) := rfl
  simp only [OpenEnd.result,directLimit,mixedLimit,change0,change1,change2,change3,
    pieces,error,Tilt.leading,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  erw [add_add_add_comm,ordered W hd p hl eq q hm hn hh]
  have u := packet (Span.phys W hh) p hl eq q
  rw [show (Span.phys W hh).b=h*W.b from rfl] at u
  simp only [u,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  have g (a b c d f : ℂ) :
      (a+b) + (c+d+f) = (a+f+b)+c+d := by abel
  apply g
end Full



end MWZ.Tie

