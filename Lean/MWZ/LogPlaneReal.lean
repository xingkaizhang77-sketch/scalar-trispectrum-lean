module
public import MWZ.LogPlaneUniform
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Real-axis identification from the free equation. At no point is the Hankel function replaced by its asymptotics. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

theorem match_real {V : ℂ → ℂ} (d : Differentiable ℂ V) (F : ℝ → State)
    (df : ∀ t : ℝ, HasDerivAt F (act (V t) (F t)) t) (x : ℝ) :
    total V (F 0) x = F x := by
  let p := F 0
  let X (t : ℝ) := t*x
  have z (t : ℝ) : along x t = (X t:ℂ) := by simp [along,X]
  have e : Continuous F := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  obtain ⟨M,m⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (e.comp (by fun_prop : Continuous X)).continuousOn
  obtain ⟨C,c⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (d.continuous.comp (by unfold along;fun_prop : Continuous (along x))).continuousOn
  let L := ‖(x:ℂ)‖ * (3+|C|)
  let U := fun n t => F (X t) - iterate V p n (along x t)
  let D := fun n t => (x:ℂ) • act (V (along x t)) (U n t)
  have b (n : ℕ) : U (n+1) 0 = 0 := by simp [U,along,X,anchor d,p]
  have j (n : ℕ) (t : ℝ) : HasDerivAt (U (n+1)) (D n t) t := by
    have h : HasDerivAt X x t := by simpa using! (hasDerivAt_id' t).mul_const x
    have u := ((df (X t)).scomp t h).sub ((step d p n (along x t)).scomp t (line x t))
    apply u.congr_deriv
    simp only [D,U,z,← act_sub,smul_sub,Complex.coe_smul]
  have dc (n : ℕ) : Continuous (D n) := by
    have i := (entire d p n).continuous
    have a := d.continuous
    unfold D U X along act
    fun_prop
  have f (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖U 0 t‖ ≤ M := by
    simpa only [U,iterate,sub_zero,Function.comp_apply] using m t ht
  have r (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖D n t‖ ≤ L * ‖U n t‖ := by
    unfold D
    unfold L
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((act_le _ _).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl ((c t ht).trans (le_abs_self C))) (norm_nonneg _))) (norm_nonneg _)
  have g : Tendsto (fun n => U n 1) atTop (𝓝 0) := by
    have v := (Real.summable_pow_div_factorial L).tendsto_atTop_zero.const_mul M
    rw [mul_zero] at v
    apply squeeze_zero_norm _ v
    intro n
    simpa [rate,mul_div_assoc] using estimate M L U D b j dc f r
      (by unfold L;positivity) n 1 (right_mem_Icc.mpr zero_le_one)
  have a := (limit d p x).const_sub (F x)
  simp only [U,X,one_mul,along,ofReal_one] at g
  exact (sub_eq_zero.mp (tendsto_nhds_unique a g)).symm
end MWZ.LogPlane
