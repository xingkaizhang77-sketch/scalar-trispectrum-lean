module
public import MWZ.RateTerms
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Both charge orientations, both powers and every graph in the selected channel. Neither the switch limit nor a late finite part is postulated. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}

variable (p : Model) (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0) = mag (K 1))
  (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ : ℝ} (hδ : 0<δ)
include hl eq hm hn hδ

set_option maxHeartbeats 750000 in
theorem product_change : MatchesRate W (fun d X z => factors X p d δ z K) := by
  unfold factors
  apply sums
  intro q
  apply sums
  intro i
  simp only [Finset.sum_mul]
  simp only [Switch.fold,Finset.mul_sum]
  apply sums
  intro t
  apply sums
  intro s
  rcases s with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Bool.not_not]
  · exact factors_term W p hl eq q (fun X => direct_reg X p _ _ _ _) (direct_growth p hn hm _ _)
      0 t i _ hδ
  · exact factors_term W p hl eq q (fun X => mix_reg X p _ _ hn _ _) (mixed_growth p hn hm _ _)
      0 t i _ hδ
  exact factors_term W p hl eq q (fun X => mix_reg X p _ _ hm _ _) (mixed_growth p hm hn _ _)
      0 t i _ hδ

theorem sequence_change : MatchesRate W (fun d X z => sequence X p d δ z K) := by
  unfold sequence
  apply sums
  intro q
  apply sums
  intro t
  rcases t with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd] <;> apply sums <;> intro s
  · exact ordered_term W p hl eq q (fun X => direct_reg X p _ _ _ _) (direct_growth p hn hm _ _)
      0 s hδ
  · exact ordered_term W p hl eq q (fun X => mix_reg X p _ _ hn _ _) (mixed_growth p hn hm _ _)
      0 s hδ
  exact ordered_term W p hl eq q (fun X => mix_reg X p _ _ hm _ _) (mixed_growth p hm hn _ _)
      0 s hδ

theorem all : MatchesRate W (fun d X z => localPart X p d δ z K) :=
  (product_change W p K hl eq hm hn hδ).add (sequence_change W p K hl eq hm hn hδ)
end MWZ.Rate
