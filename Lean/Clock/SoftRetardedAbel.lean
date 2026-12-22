module
public import Clock.SoftRetardedHard
public import Clock.AbelAverage
/-! Use the same averaging weight as the hard-vertex finite parts. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
variable {b e : ℝ} (l m : ℝ) (c : ℂ) {P U V T : Wave}

def averagedWeight (l e : ℝ) (U V T : Wave) : Wave :=
  fun t => InIn.damping e (-t)*power (ix l) t * (U t*V t*T t)/(t:ℂ)^4

private def extra (e : ℝ) : Wave :=
  fun t => exp (↑(e/2:ℝ)*t)*(1-(e:ℂ)*t)

private lemma extra_bound (he : 0 < e) {t : ℝ} (ht : t < 0) : ‖extra e t‖ ≤ 2 := by
  have p := mul_neg_of_pos_of_neg he ht
  rw [extra,norm_mul,← ofReal_mul,← ofReal_mul,← ofReal_one,← ofReal_sub,norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-e*t),norm_exp,ofReal_re,
    ← neg_neg (e/2*t),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (-(e/2*t))]

lemma averaged_integrable (he : 0 < e) (hb : b < 0) (hu : linearGrowth U)
    (hv : linearGrowth V) (ht : linearGrowth T) :
    IntegrableOn (fun t => averagedWeight l e U V T t * power (3/2) t) (Iic b) := by
  have m := hard_integrable l (half_pos he) hb hu hv ht
  have h : Continuous (extra e) := by unfold extra;fun_prop
  have eq (t : ℝ) : averagedWeight l e U V T t * power (3/2) t =
      extra e t * (hardWeight l (e/2) U V T t * power (3/2) t) := by
    simp only [averagedWeight,hardWeight,extra,InIn.damping,ofReal_neg,neg_mul,mul_neg,neg_neg]
    rw [show exp ((e:ℂ)*t) = exp (↑(e/2:ℝ)*t)*exp (↑(e/2:ℝ)*t) by
      rw [← exp_add,ofReal_div,ofReal_ofNat]; congr 1; ring]
    ring
  simp_rw [eq]
  apply (m.norm.const_mul 2).mono' (h.aestronglyMeasurable.mul m.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht'
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (extra_bound he ((mem_Iic.mp ht').trans_lt hb)) (norm_nonneg (hardWeight l (e/2) U V T t * power (3/2) t))

theorem averaged_limit (h : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P)
    (he : 0 < e) (hb : b < 0) (hu : linearGrowth U) (hv : linearGrowth V) (ht : linearGrowth T) :
    Tendsto (fun k => ∫ t in Iic b, averagedWeight l e U V T t * softError l m c P k t)
      (𝓝[>] 0) (𝓝 0) :=
  (global_limit l m c h hp measurableSet_Iic (Iic_subset_Iio.mpr hb) _
    (averaged_integrable l he hb hu hv ht)).2

end Clock.Bulk.SoftRetarded
