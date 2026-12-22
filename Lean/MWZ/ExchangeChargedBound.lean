module
public import MWZ.ExchangeChargedSwitch
public import MWZ.ExchangeCarrierApply
/-! Products of the two regular homogeneous solutions with a
nonoscillatory, absolutely convergent primitive. Shifting the
Mellin weight by −2 is what leaves a whole inverse power of time. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External
variable {k D z w : ℂ} {U V : Wave} {x C : ℝ} {n : ℕ}

lemma area (hx : x≤ -1) :
    (∫ t in Iic x, (-t)^((-7/2):ℝ)) = (2/5)*(-x)^((-5/2):ℝ) := by
  have i := (power_tail (by norm_num : (-7/2:ℝ)< -1)).mono_set (Iic_subset_Iic.mpr hx)
  have d (t : ℝ) (ht : t ∈ Iic x) :
      HasDerivAt (fun y : ℝ => (2/5)*(-y)^((-5/2):ℝ)) ((-t)^((-7/2):ℝ)) t := by
    have l := neg_pos.mpr (neg ((mem_Iic.mp ht).trans hx))
    apply (((hasDerivAt_id' t).neg.rpow_const (p:=(-5/2:ℝ)) (.inl l.ne')).const_mul (2/5)).congr_deriv
    rw [Pi.neg_apply,show (-5/2:ℝ)-1 = -7/2 by norm_num];ring
  have j := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/2)).comp
    (tendsto_neg_atBot_atTop (G:=ℝ))).const_mul (2/5)
  simp only [Function.comp_def,mul_zero,← neg_div] at j
  rw [integral_Iic_of_hasDerivAt_of_tendsto' d i j,sub_zero]

lemma product_bound (b : Growth U (3/2) C) (g : Growth V (3/2) C)
    (hn : n≤1) (hz : z.re = -2) (hw : w.re=0) (hx : x≤ -1) :
    ‖U x * past n z w V x‖*(-x) ≤ C^2 * (2/5) := by
  have i := (power_tail (by norm_num : (-7/2:ℝ)< -1)).mono_set (Iic_subset_Iic.mpr hx)
  have m : ‖past n z w V x‖ ≤ ∫ t in Iic x, C * (-t)^((-7/2):ℝ) :=
    norm_integral_le_of_norm_le (i.const_mul C)
      ((ae_restrict_mem measurableSet_Iic).mono fun _ ht => low_cap g hn hz hw.ge
        ((mem_Iic.mp ht).trans hx))
  rw [integral_const_mul,area hx] at m
  have p := neg_pos.mpr (neg hx)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (b.bound _ hx) m (norm_nonneg _)
    ((norm_nonneg _).trans (b.bound _ hx))) p.le).trans_eq
  have h : (-x)^((3/2):ℝ)*(-x)^((-5/2):ℝ)*(-x)=1 := by
    rw [← Real.rpow_add p,show (3/2:ℝ)+ -5/2= -1 by norm_num,
      Real.rpow_neg_one,inv_mul_cancel₀ p.ne']
  linear_combination C^2*(2/5)*h

lemma regular_past (g : Growth U (3/2) C) (hn : n≤1) (hz : z.re = -2)
    (hw : w.re=0) : Reg (past n z w U) := by
  have i := (power_tail (by norm_num : (-7/2:ℝ)< -1)).const_mul C
  have l : IntegrableOn (entry n z w U) (Iic (-1)) := by
    apply i.mono'
    · exact ((cont_entry _ _ _ g.cont).mono
        (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using low_cap g hn hz hw.ge ht
  have c := cont_entry n z w g.cont
  have m : EqOn (past n z w U)
      (fun x => past n z w U (-1) + ∫ t in (-1:ℝ)..x, entry n z w U t) (Iio 0) := by
    intro t ht
    have r := ((c.mono (negInterval neg_one_lt_zero ht)).intervalIntegrable (μ:=volume))
    have e : IntegrableOn (entry n z w U) (Iic t) := by
      rcases le_total t (-1) with h|h
      · exact l.mono_set (Iic_subset_Iic.mpr h)
      rw [← Iic_union_Ioc_eq_Iic h]
      exact l.union r.1
    dsimp only
    rw [← intervalIntegral.integral_Iic_sub_Iic l e]
    simp only [past]
    ring
  apply ContinuousOn.congr _ m
  intro t ht
  exact ((intervalIntegral.integral_hasDerivAt_right
    (c.mono (negInterval neg_one_lt_zero ht)).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Iio t ht)
    (c.continuousAt (Iio_mem_nhds ht))).const_add _).continuousAt.continuousWithinAt

end MWZ.ExchangeCharged
