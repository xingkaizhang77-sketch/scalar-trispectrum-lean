module
public import MWZ.RateOrdered
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The same estimates apply to the unrestricted product with the actual two Wightman coefficients. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v e : ℝ) (z : Bool)
variable (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (j : Fin n) {δ : ℝ}

include hl eq hg u in
lemma free_change (w : ℝ) (hδ : 0<δ) :
    MatchesRate W (fun d X z => moment X d z (Split.mixed p k l q y) 0 a₀ v *
      Switch.signed X (d+δ) w G j) := by
  simp only [Switch.signed,Finset.mul_sum]
  apply sums
  intro a
  apply (compare_box p hl eq q y a₀ v hg u j w a false W hδ).replace
  refine .of_forall fun d X mode => ?_
  rw [selected X p hl q y a₀ v d mode k,boxValue,Split.moment,mul_comm,← integral_mul_const]
  have z (c : ℝ) : test false c = univ := by ext; simp [test]
  simp only [inner,z]

include hl eq hg u in
lemma weighted (i : Bool) (w : ℝ) (hδ : 0<δ) :
    MatchesRate W (fun d X z => Join.packet p i (moment X d z (Split.mixed p k l q y) 0) *
      Switch.signed X (d+δ) w G j) := by
  simp only [Join.packet,Finset.sum_mul,mul_assoc]
  apply sums
  intro a
  exact ((free_change W p hl eq q y (!a) (index p.m i) hg u j w hδ).mul _).mul _

include hl eq hg u in
theorem factors_term (t : Order.Tag) (i : Bool) (w : ℝ) (hδ : 0<δ) :
    MatchesRate W (fun d X z => left X p d i z k l q t * Switch.signed X (d+δ) w G j) := by
  rcases t with m|⟨_|_,s⟩ <;> simp only [left,Tilt.sumEnd,Bool.not_not]
  · apply same
    intro d X
    have h : moment X d false (Split.direct p k l q m) 0 = moment X d true (Split.direct p k l q m) 0 := by
      funext a v
      simp only [moment,one]
    rw [h]
  · exact weighted W p hl eq q s hg u j i w hδ
  exact weighted W p (eq.symm ▸ hl) eq.symm q s hg u j i w hδ

include hl eq hg u in
theorem ordered_term (t : Order.Tag) (hδ : 0<δ) :
    MatchesRate W (fun d X z => Order.against X (Tilt.tilt (d+δ) G) j (prior X p d z k l q t)) := by
  rcases t with m|⟨_|_,s⟩ <;> simp only [prior]
  · apply same
    intro d X
    rw [one]
  · exact ordered_change W p hl eq q s hg u j hδ
  exact ordered_change W p (eq.symm ▸ hl) eq.symm q s hg u j hδ
end MWZ.Rate
