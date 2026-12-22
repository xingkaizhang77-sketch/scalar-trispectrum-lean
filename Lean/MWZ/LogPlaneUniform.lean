module
public import MWZ.LogPlaneBound
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform convergence on every compact set in logarithmic time. No large-mass or late-time hypothesis. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

variable {V : ℂ → ℂ} (d : Differentiable ℂ V) (p : State)
def total (V : ℂ → ℂ) (p : State) (x : ℂ) := ∑' n, diff V p n x
include d

lemma uniform (R : ℝ) : ∃ L : ℝ, ∀ n : ℕ, ∀ x : ℂ, ‖x‖ ≤ R →
    ‖diff V p n x‖ ≤ ‖p‖ * (L^n / n.factorial) := by
  obtain ⟨C,c⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn d.continuous.continuousOn
  let L := |R| * (3+|C|)
  refine ⟨L,fun n x hx => ?_⟩
  let U := fun n t => diff V p n (along x t)
  let D := fun n t => x • act (V (along x t)) (U n t)
  have j (n : ℕ) (t : ℝ) : HasDerivAt (U (n+1)) (D n t) t :=
    (deriv d p n (along x t)).scomp t (line x t)
  have z (n : ℕ) : U (n+1) 0 = 0 := by simp only [U,diff,along,ofReal_zero,zero_mul,anchor d,sub_self]
  have r (n : ℕ) : Continuous (D n) := by
    have b (q : ℕ) := (entire d p q).continuous
    have a := d.continuous
    unfold D U diff along act
    fun_prop
  have o (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ‖U 0 t‖ ≤ ‖p‖ := by simp only [U,first d,le_refl]
  have h (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖D n t‖ ≤ L * ‖U n t‖ := by
    have a := c (along x t) (by simpa only [Metric.mem_closedBall,dist_zero_right] using (bound x ht).trans hx)
    unfold D
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_left (act_le _ _) (norm_nonneg x)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hx.trans (le_abs_self R))
      (add_le_add le_rfl (a.trans (le_abs_self C))) (by positivity) (abs_nonneg _)) (norm_nonneg _)
  have v := estimate ‖p‖ L U D z j r o h (by unfold L; positivity) n 1 (right_mem_Icc.mpr zero_le_one)
  simpa [U,along,rate,mul_div_assoc] using v

lemma series (x : ℂ) : Summable (fun n => diff V p n x) := by
  obtain ⟨L,u⟩ := uniform d p ‖x‖
  exact .of_norm_bounded ((Real.summable_pow_div_factorial L).mul_left ‖p‖) fun n => u n x le_rfl

theorem holomorphic : Differentiable ℂ (total V p) := by
  have e : TendstoLocallyUniformlyOn (fun t : Finset ℕ => fun x => ∑ n ∈ t, diff V p n x)
      (total V p) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R,b⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun z : ℂ => z) K)
    obtain ⟨L,u⟩ := uniform d p R
    exact tendstoUniformlyOn_tsum ((Real.summable_pow_div_factorial L).mul_left ‖p‖)
      (fun n x h => u n x (b x h))
  rw [← differentiableOn_univ]
  apply e.differentiableOn _ isOpen_univ
  apply Eventually.of_forall
  intro s
  exact (Differentiable.fun_sum fun i _ => (entire d p (i+1)).sub (entire d p i)).differentiableOn

lemma limit (x : ℂ) : Tendsto (fun n => iterate V p n x) atTop (𝓝 (total V p x)) := by
  apply (series d p x).hasSum.tendsto_sum_nat.congr
  intro n
  simpa only [diff,iterate,sub_zero] using Finset.sum_range_sub (fun n => iterate V p n x) n

end MWZ.LogPlane
