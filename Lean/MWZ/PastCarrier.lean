module
public import MWZ.PastMode
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK.Initial
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
variable {z d : ℂ} {β t : ℝ} {f F : Wave}

def carrier (z d : ℂ) (t : ℝ) := (t:ℂ)^z * exp (d*t)
lemma carrier_norm (ht : 0<t) (h : d.re = 0) :
    ‖carrier z d t‖ = t^z.re := by
  simp [carrier,norm_exp,h,norm_cpow_eq_rpow_re_of_pos ht]

lemma carrier_deriv (ht : 0<t) :
    HasDerivAt (carrier z d) ((d+z/t)*carrier z d t) t := by
  have n := ofReal_ne_zero.mpr ht.ne'
  have c := ((hasDerivAt_id' (t:ℂ)).cpow_const (c := z) (ofReal_mem_slitPlane.mpr ht)).comp_ofReal
  apply (c.mul ((dreal t).const_mul d).cexp).congr_deriv
  simp only [carrier,cpow_sub _ 1 n,cpow_one]
  field_simp
  ring

lemma fast (h : Tall.bounded F) (d0 : d.re=0) (hd : d ≠ 0)
    (hz : z.re=β) (hb : β<1)
    (a : ∀ t : ℝ, 0<t → f t = carrier z d t * F t) : Nonempty (Early β f) := by
  obtain ⟨C,c,j⟩ := h
  have v (x : ℝ) := j 0 ⟨le_rfl,le_rfl⟩ x
  refine ⟨⟨d,hd,z,fun t => carrier z d t * deriv F t,C,c,hb,?_,?_,?_,?_⟩⟩
  · intro t ht
    have m := zero_lt_one.trans_le ht
    have b := (carrier_deriv (z := z) (d := d) m).mul (v t ht).2.1.hasDerivAt
    apply (b.congr_of_eventuallyEq ((eventually_gt_nhds m).mono a)).congr_deriv
    rw [a t m]
    ring
  · intro t ht
    have m := zero_lt_one.trans_le ht
    rw [a t m,norm_mul,carrier_norm m d0,hz,mul_comm]
    exact mul_le_mul_of_nonneg_right (v t ht).1 (by positivity)
  · intro t ht
    have m := zero_lt_one.trans_le ht
    rw [norm_mul,carrier_norm m d0,hz,Real.rpow_sub m,Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left (v t ht).2.2 (by positivity : 0 ≤ t^β)).trans
      (le_of_eq (by ring))
  · exact (show ContinuousOn (carrier z d) (Ioi 1) from fun t ht =>
      (carrier_deriv (zero_lt_one.trans (mem_Ioi.mp ht))).continuousAt.continuousWithinAt).aestronglyMeasurable
        measurableSet_Ioi |>.mul (measurable_deriv F).aestronglyMeasurable
end MWZ.Past
