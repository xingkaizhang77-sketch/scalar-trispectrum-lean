module
public import MWZ.PulsePair
/-! Exact early-cutoff moment of a power with a linear phase. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000

def tone (z : ℂ) (ω T : ℝ) := (T:ℂ)^z * exp (I*ω*T)
def moment (z : ℂ) (ω e : ℝ) :=
  (e:ℂ)^2 * (tilt (-I*ω) e ^ (-(z+2)) * Gamma (z+2))

lemma tone_cont (z : ℂ) (ω : ℝ) : ContinuousOn (tone z ω) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (by fun_prop)
  exact continuous_ofReal.continuousOn.cpow_const (fun t ht => Or.inl (mem_Ioi.mp ht))

lemma size (z : ℂ) (ω : ℝ) {t : ℝ} (ht : 0 < t) : ‖tone z ω t‖ = t ^ z.re := by
  rw [tone,norm_mul,norm_cpow_eq_rpow_re_of_pos ht]
  simp [norm_exp,mul_re]

lemma damped (z : ℂ) (ω : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (fun t => damping e t * tone z ω t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero z.re e he).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (z.re+1) e he).mul_const e)
  rw [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_mul,size _ _ ht,damping,norm_mul,norm_exp,Real.rpow_add ht,Real.rpow_one,
    ← ofReal_mul,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  simp only [mul_re,neg_re,ofReal_re,neg_im,ofReal_im,neg_zero,zero_mul,sub_zero]
  ring

lemma average_tone {z : ℂ} (hz : 0 < z.re) (ω : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (observation (fun w => tone z ω (-w.a)) e) (𝓝[>] 0) (𝓝 (moment z ω e)) := by
  have l := ((damped z ω he).comp tendsto_inv_nhdsGT_zero).add
    ((time_limit (y := z+2) (z := tilt (-I*ω) e)
      (by simp;linarith) (by simp [tilt,he]) tendsto_id tendsto_inv_nhdsGT_zero).const_mul
        ((e:ℂ)^2))
  rw [zero_add] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds one_pos)] with a ha hs
  have p := mem_Ioi.mp ha
  rw [observation,average_ext e a p hs (G := tone z ω)
    (fun t ht => by simp [sampleAt,p,ht]),InIn.average]
  simp only [Function.comp_apply, id_eq, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have h := ofReal_ne_zero.mpr (InIn.pos p hs ht).ne'
  dsimp only
  rw [InIn.M,weightAt,tone,tilt,show z + 2 - 1 = z + 1 by ring,cpow_add _ _ h,cpow_one,
    show -(((e:ℂ) + -I*ω)*t) = -(e:ℂ)*t + I*ω*t by ring,exp_add]
  ring

theorem fast {z : ℂ} (hz : 0 < z.re) {ω : ℝ} (hω : ω ≠ 0) :
    Reads (fun w => tone z ω (-w.a)) 0 := by
  refine ⟨?_,moment z ω,fun e he => average_tone hz ω he,?_⟩
  · intro e a _ ha hs
    have c := (tone_cont z ω).mono (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => InIn.pos ha hs ht)
    have d : EqOn (sampleAt (fun w => tone z ω (-w.a)) a) (tone z ω) (uIcc a a⁻¹) := by
      intro t ht
      simp [sampleAt,ha,InIn.pos ha hs ht]
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      (c.congr d)).intervalIntegrable
  have c : ContinuousAt (fun x : ℂ => x^(-(z+2))*Gamma (z+2)) (-I*ω) :=
    (continuousAt_id.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inr (by simp [hω])))).mul continuousAt_const
  have b := (continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have d : Tendsto (tilt (-I*ω)) (𝓝[>] 0) (𝓝 (-I*ω)) := by
    simpa using! b.add_const (-I*ω)
  simpa only [ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using! (b.pow 2).mul (c.tendsto.comp d)

end MWZ.Pulse
