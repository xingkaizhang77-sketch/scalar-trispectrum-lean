module
public import MWZ.AttachContact
public import Clock.SoftRetardedAbel
/-! Direct nonderivative vertices. The Taylor subtraction in the hard
test function includes the common Abel weight. Its reference is the
constant term of the hard polynomial, independent of the SK sign. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open Clock.Bulk.SoftRetarded
variable {e : ℝ} {U V T : Wave} {N : ℂ} (l : ℝ)

/-- At the origin the survival function has no term linear in time. -/
lemma quadratic (e : ℝ) : quad (fun t => InIn.damping e (-t) - 1) := by
  let z : Wave := fun t => (e:ℂ) * ↑(-t)
  have h : Tendsto z future (𝓝 0) := by
    simpa only [z,ofReal_neg,ofReal_zero,neg_zero,mul_zero] using
      (((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))).neg).const_mul (e:ℂ)
  apply IsBigO.of_bound (3*‖e‖^2)
  filter_upwards [h.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with t ht
  have g := InIn.Taylor (z t) (le_of_lt ht)
  simpa only [z,InIn.damping,← neg_mul,norm_mul,norm_real,norm_neg,mul_pow,norm_pow,mul_assoc] using g

def subtracted (l e : ℝ) (U V T : Wave) (N : ℂ) (t : ℝ) :=
  Bulk.power (ix l) t * (InIn.damping e (-t) * (U t*V t*T t) - N)/(t:ℂ)^4

lemma regular (hu : linearGrowth U) (hv : linearGrowth V) (ht : linearGrowth T) :
    Bulk.Reg (fun t => subtracted l e U V T N t * Bulk.power (3/2) t) := by
  have f (z : ℂ) : Bulk.Reg (Bulk.power z) :=
    fun x hx => (power_deriv z x hx).continuousAt.continuousWithinAt
  have g : Continuous (fun t => InIn.damping e (-t)) := by unfold InIn.damping;fun_prop
  exact (((f _).mul ((g.continuousOn.mul ((hu.1.mul hv.1).mul ht.1)).sub continuousOn_const)).div
    (continuous_ofReal.pow 4).continuousOn
      (fun _ hy => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))).mul (f _)

lemma reference {b : ℝ} (hb : b<0) :
    IntegrableOn (fun t : ℝ => Bulk.power (ix l) t * N / (t:ℂ)^4 *
      Bulk.power (3/2) t) (Iic b) := by
  have g := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr (integrableOn_Ioi_rpow_of_lt
      (show (-(5/2):ℝ)< -1 by norm_num) (show (0:ℝ)<(-b)/2 by linarith))
  have q : Iic b ⊆ (fun t => -t) ⁻¹' Ioi (-b/2) := by
    intro t ht
    change -b/2 < -t
    linarith [mem_Iic.mp ht]
  have f (z : ℂ) : Bulk.Reg (Bulk.power z) :=
    fun x hx => (power_deriv z x hx).continuousAt.continuousWithinAt
  have d : Bulk.Reg (fun t : ℝ => Bulk.power (ix l) t * N / (t:ℂ)^4 * Bulk.power (3/2) t) :=
    (((f _).mul continuousOn_const).div (continuous_ofReal.pow 4).continuousOn
      (fun _ hy => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))).mul (f _)
  apply ((g.mono_set q).const_mul ‖N‖).mono'
    ((d.mono (Iic_subset_Iio.mpr hb)).aestronglyMeasurable measurableSet_Iic)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have a : 0 < -t := by linarith [mem_Iic.mp ht]
  rw [norm_mul,norm_div,norm_mul,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos a,
    norm_cpow_eq_rpow_re_of_pos a,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg (neg_pos.mp a)]
  change _ ≤ ‖N‖ * (-t)^(-(5/2):ℝ)
  norm_num [ix]
  rw [div_mul_eq_mul_div,mul_div_assoc,← Real.rpow_natCast,← Real.rpow_sub a]
  norm_num

lemma envelope (h : quad (fun t => U t*V t*T t-N)) (he : 0<e)
    (hu : linearGrowth U) (hv : linearGrowth V) (ht : linearGrowth T) :
    IntegrableOn (fun t => subtracted l e U V T N t * Bulk.power (3/2) t) (Iio 0) := by
  have b : bounded (fun t => InIn.damping e (-t)) :=
    (((show Continuous (fun t => InIn.damping e (-t)) by unfold InIn.damping;fun_prop).tendsto 0
      ).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have a : quad (fun t => InIn.damping e (-t)*(U t*V t*T t)-N) := by
    apply ((b.times h).add ((quadratic e).const_mul_left N)).congr_left
    intro t
    ring
  obtain ⟨C,_,q⟩ := a.exists_pos
  obtain ⟨x,hx,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp q.bound
  let y : ℝ := x
  have hy : y < 0 := hx
  rw [show Iio (0:ℝ) = Iic y ∪ Ioo y 0 from by
    ext t;simp;constructor
    · exact fun h => (le_or_gt t y).imp_right fun ht => ⟨ht,h⟩
    · rintro (v | v)
      · exact v.trans_lt hy
      · exact v.2,integrableOn_union]
  constructor
  · have i := (averaged_integrable l he hy hu hv ht).sub
      ((reference l (N := N) (b := y) hy))
    apply i.congr
    exact .of_forall fun t => by simp only [subtracted,averagedWeight,Pi.sub_apply];ring
  have j : IntervalIntegrable (fun t : ℝ => (-t)^(-(1/2:ℝ))) volume y 0 := by
    simpa only [zero_sub,neg_neg,neg_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := -y) (b := 0)
        (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
  apply (((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp j).const_mul C).mono'
    (((regular l hu hv ht).mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : t ∈ Ioo x 0 := ⟨ht.1,ht.2⟩
  have p := neg_pos.mpr ht.2
  rw [subtracted,norm_mul,norm_div,norm_mul,Bulk.power,Bulk.power,
    norm_cpow_eq_rpow_re_of_pos p,norm_cpow_eq_rpow_re_of_pos p,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg ht.2]
  simp only [ix,mul_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,Real.rpow_zero,one_mul]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (w ht') (by positivity))
    (Real.rpow_nonneg p.le _)).trans
  rw [norm_pow,Real.norm_eq_abs,abs_of_neg ht.2,mul_div_assoc,mul_assoc,
    ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub p,← Real.rpow_add p]
  norm_num
end MWZ.ExchangeDirect
