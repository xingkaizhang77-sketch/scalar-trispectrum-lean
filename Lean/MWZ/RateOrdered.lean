module
public import MWZ.RateMatch
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Two mixed placements with either sign of the commutator. The indicator depends on the actual time integrated on the other side. -/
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
theorem ordered_change (hδ : 0<δ) :
    MatchesRate W (fun d X z => Order.against X (Tilt.tilt (d+δ) G) j
      (Order.act X p.m (tilt z d (Split.mixed p k l q y)) 0)) := by
  unfold Order.against
  apply sums
  intro a
  have h (i : Bool) := (compare_box p hl eq q y (a j) (index p.m i) hg u j
    (index p.m (!i)) a true W hδ).mul (coeff p (a j) i)
  apply (sums h).replace
  filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd
  intro X z
  have m (i : Bool) := box_int hg u j (index p.m (!i)) a true X (add_pos hd.1 hδ)
      (source_int p hl eq q y (a j) (index p.m i) d z hd.1 hd.2.le)
  simp only [boxValue,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (m i).const_mul (coeff p (a j) i))]
  apply integral_congr_ae
  filter_upwards [box_mem X] with t ht
  rw [act X p hl q y (a j) d z k ((ht j (mem_univ _)).2.trans_lt X.hb),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma one (d : ℝ) (F : Weight 1) : tilt false d F = tilt true d F := by
  funext a t
  have u : ‖t‖ = ‖t 0‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm t 0)
    intro i
    fin_cases i; exact le_rfl
  simp [tilt,switch,simple,Tilt.switch,Tilt.length,u,ofReal_exp]
end MWZ.Rate
