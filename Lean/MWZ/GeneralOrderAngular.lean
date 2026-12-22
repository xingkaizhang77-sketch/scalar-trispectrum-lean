module
public import MWZ.GeneralOrderResult

/-! Continuity of the *evaluated* ordered reference in the hard ratio.
The bound on the dimensionless angular integral is uniform up to and
through ratio one. It does not require termwise continuation of a
strict power series to its circle of convergence. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

open Clock.InIn Clock.InIn.Ordered

variable (j k : ℕ)
lemma ratio_bound {r t : ℝ} (hr : 0<r) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖Ordered.ratio j k r t‖ ≤ 1 := by
  have a := mul_nonneg hr.le ht.1.le
  rw [Ordered.ratio,norm_div,norm_pow,norm_pow,← ofReal_one,← ofReal_sub,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg (by linarith : 0 ≤ 1+r*t)]
  exact div_le_one_of_le₀ ((pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])).trans
    (one_le_pow₀ (by linarith))) (by positivity)

lemma angle_inner :
    ContinuousOn (fun r => ∫ t, Ordered.ratio j k r t ∂Ordered.interval) (Ioi 0) := by
  apply continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · intro r hr
    have c : ContinuousOn (Ordered.ratio j k r) (Ioc (0:ℝ) 1) := by
      unfold Ordered.ratio
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      intro t ht
      exact pow_ne_zero _ (ofReal_ne_zero.mpr (show 0<1+r*t by
        exact add_pos one_pos (mul_pos hr ht.1)).ne')
    exact c.aestronglyMeasurable measurableSet_Ioc
  · intro r hr
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    exact ratio_bound j k hr ht
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    unfold Ordered.ratio
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    intro r hr
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (show 0<1+r*t from
      add_pos one_pos (mul_pos hr ht.1)).ne')

lemma angle_cont (w : ℝ) (n : ℕ) : ContinuousOn (Ordered.angular w n j k) (Ioi 0) := by
  have c := angle_inner j k
  unfold Ordered.angular
  apply continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · intro h hh
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply ContinuousOn.mul
    · intro v hv
      exact ((continuous_ofReal.continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.mpr hv.1))).continuousWithinAt
    · exact c.comp (continuous_const.mul continuous_id).continuousOn
        fun _ hv => mul_pos hh hv.1
  · intro h hh
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with v hv
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hv.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hv.1.le hv.2
      (by norm_num [Clock.s,ix]; linarith [Nat.cast_nonneg (α := ℝ) n]))).trans
    have eq : (∫ _v : ℝ, (1:ℝ) ∂Ordered.interval) = 1 := by
      simp [Ordered.interval,Real.volume_real_Ioc]
    refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans eq.le
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    exact ratio_bound j k (mul_pos hh hv.1) ht
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with v hv
    exact continuousOn_const.mul (c.comp (continuous_id.mul continuous_const).continuousOn
      fun _ ht => mul_pos ht hv.1)

lemma value_continuous (p : End) (n : ℕ) (z : ℂ) :
    ContinuousOn (Ordered.value p n z) (Ioi 0) := by
  unfold Ordered.value Ordered.piece
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.mul (((continuous_ofReal.pow _).mul
    continuous_const).continuousOn.mul (angle_cont _ _ _ _))

lemma regular_cont (p : Model) (n : ℕ) (u : Bool) :
    ContinuousOn (Central.regularValue p n u) (Ioi 0) :=
  continuousOn_const.mul ((value_continuous _ _ _).sub (value_continuous _ _ _))

end MWZ.GeneralOrder
