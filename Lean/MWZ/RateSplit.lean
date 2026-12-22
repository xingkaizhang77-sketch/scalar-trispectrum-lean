module
public import MWZ.RateCap
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The wedge without a moving upper bound uses the oscillatory primitive. The other part fits inside a box controlled by the remote time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

def free (o : Bool) := if o then wedge false else wedge true ∪ wedge false
lemma free_ms (o : Bool) : MeasurableSet (free o) := by
  cases o
  · exact (wedge_meas _).union (wedge_meas _)
  exact wedge_meas false

def weight (d c : ℝ) (o : Bool) := Real.exp (-(d * if o then |c| else 0))
lemma weights {d : ℝ} (hd : 0<d) (c : ℝ) (o : Bool) :
    0 < weight d c o ∧ weight d c o ≤ 1 := by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le ?_))⟩
  split <;> first | exact abs_nonneg _ | exact le_rfl

lemma size_rest (o : Bool) {x : Times 2} (hx : Tilt.neg x) (h : x ∈ (free o)ᶜ)
    {b c : ℝ} (j : x ∈ domain b c o) (off : x 0 ≠ x 1) :
    ‖x‖ ≤ 1 + if o then |c| else 0 := by
  have m := hx 0
  have n := hx 1
  have g : ‖x‖ = max (-x 0) (-x 1) := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg
      (show 0 ≤ max (-x 0) (-x 1) from le_max_of_le_left (neg_nonneg.mpr m.le))).mpr ?_) ?_
    · intro r
      fin_cases r <;> simp [Real.norm_eq_abs, abs_of_neg m, abs_of_neg n]
    · simpa [Real.norm_eq_abs, abs_of_neg m, abs_of_neg n] using
        (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  rw [g]
  have a := j.2.2
  cases o <;> simp only [free,ite_true,Bool.false_eq_true,ite_false,mem_compl_iff,mem_union,
    Past.wedge,mem_ofPred_eq,max_lt_iff,not_or,not_and] at h a ⊢
  · rcases lt_or_gt_of_ne off with r|r
    · have := h.1 (neg_lt_neg r)
      exact max_le (by linarith) (by linarith)
    have := h.2 (neg_lt_neg r)
    exact max_le (by linarith) (by linarith)
  · have := neg_le_abs c
    have ac := j.2.2 rfl
    rcases lt_or_gt_of_ne off with r|r
    · exact max_le (by linarith) (by linarith)
    have j' := h (neg_lt_neg r)
    exact max_le (by linarith) (by linarith)

lemma rest (k l : Vec) {d : ℝ} (hd : 0<d) (e b c : ℝ) (o : Bool)
    {x : Times 2} (hx : Tilt.neg x) :
    weight d c o * ‖((free o)ᶜ).indicator ((domain b c o).indicator
      (Branch.mixedTest p k l q y a₀ v e)) x‖ ≤ capped p q y a₀ v k l d e x := by
  have n : 0 ≤ capped p q y a₀ v k l d e x := by unfold capped cap; positivity
  by_cases h : x ∈ (free o)ᶜ
  · rw [indicator_of_mem h]
    by_cases j : x ∈ domain b c o
    · rw [indicator_of_mem j]
      by_cases z : x 0 = x 1
      · rw [Branch.mixedTest,equalTime _ _ z,zero_mul,norm_zero,mul_zero]
        exact n
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [weight,cap,← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (size_rest o hx h j z) hd.le]
    rw [indicator_of_notMem j,norm_zero,mul_zero]
    exact n
  rw [indicator_of_notMem h,norm_zero,mul_zero]
  exact n
end MWZ.Rate
