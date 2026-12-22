module
public import MWZ.CommonOuterBase
public import MWZ.CommonSourceProduct
/-! The early endpoint of the reference primitive vanishes. At the
common late surface each branch grows as |b|^(-3/2). -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

lemma identity (p : Model) (u : Bool) (hx : x<0) :
    Bulk.power (-z p (!u)) x =
      Bulk.power (ix p.l) x * Bulk.power (Δ (index p.m u)) x / (↑(-x):ℂ)^3 := by
  have h : -z p (!u) = ix p.l + Δ (index p.m u) - ((3:ℕ):ℂ) := by
    cases u <;> simp [CommonBC.z,Δ,ix,index] <;> ring
  have n := ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'
  rw [h,Bulk.power,Bulk.power,Bulk.power,cpow_sub _ _ n,cpow_add _ _ n,cpow_natCast]

lemma deriv (p : Model) (a : Bool) (N : ℂ) (hk : 0<k) (hx : x<0) :
    HasDerivAt (mainOuter p k a N) (ref p a k N x) x := by
  have h (u : Bool) := (power_deriv (-z p (!u)) x hx).const_mul (coef p k a N u)
  unfold mainOuter
  simp only [Fintype.sum_bool]
  convert (h true).add (h false) using 1
  rw [ref,approx,Split.power_decompose hk hx]
  simp only [Fintype.sum_bool,coef,identity p _ hx, ofReal_neg]
  have hn := ofReal_ne_zero.mpr hx.ne
  have m := z_ne p true
  have n := z_ne p false
  simp only [Bool.not_true,Bool.not_false]
  field_simp
  ring

lemma vanishes (p : Model) (k : ℝ) (a : Bool) (N : ℂ) :
    Tendsto (mainOuter p k a N) atBot (𝓝 0) := by
  have w (u : Bool) : Tendsto (Bulk.power (-z p u)) atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp
      tendsto_neg_atBot_atTop).congr'
    filter_upwards [Orders.negBot] with t ht
    simp only [Function.comp_apply,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
      neg_re,z_re]
  unfold mainOuter
  simpa only [Fintype.sum_bool,mul_zero,add_zero] using
    (((w (!true)).const_mul (coef p k a N true)).add
      ((w (!false)).const_mul (coef p k a N false)))

lemma ref_int (p : Model) (a : Bool) (N : ℂ) (hk : 0<k) (hb : b<0) :
    IntegrableOn (ref p a k N) (Iic b) := by
  have d := factor_reg (pw (ix p.l)) (approx_reg p a hk)
  obtain ⟨B,_,g⟩ := BD.Schlafli.global_bound (Action.mu_pos p.principal).ne'
  apply Integrable.const_mul
  apply ((ExchangeDirect.reference p.l (N := 1) hb).norm.mul_const B).mono'
    ((d.mono (Iic_subset_Iio.mpr hb)).aestronglyMeasurable measurableSet_Iic)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have q := (g _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ((mem_Iic.mp ht).trans_lt hb))).2
  have m : ‖approx p a k t‖ = ‖Bulk.power (3/2) t‖ * ‖BD.Schlafli.leading p.m (-k*t)‖ := by
    cases a <;> simp [approx,Split.psi,BD.Schlafli.approxMode]
  simp only [density, norm_div,norm_mul,m,mul_one]
  rw [← mul_assoc,← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left q (by positivity)

lemma eval_ref (p : Model) (a : Bool) (N : ℂ) (hk : 0<k) (hb : b<0) :
    (∫ t in Iic b, ref p a k N t) = mainOuter p k a N b := by
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t ht => deriv p a N hk ((mem_Iic.mp ht).trans_lt hb))
    (ref_int p a N hk hb) (vanishes p k a N)

lemma past {F : Wave} (h : IntegrableOn F (Iio 0)) :
    Tendsto (fun b => ∫ t in Iic b, F t) future (𝓝 (∫ t in Iio 0, F t)) := by
  apply (Orders.plain_ends h).toLate.congr'
  filter_upwards [Orders.negTop] with b hb
  exact (intervalIntegral_tendsto_integral_Iic b (h.mono_set (Iic_subset_Iio.mpr hb))
    (tendsto_id (x:=atBot))).limUnder_eq

lemma convergence {L : Wave} (h : Good p a k e L N) (hk : 0<k) :
    ∃ V : ℂ, Tendsto (fun b => (∫ t in Iic b, outer p a k e L t) - mainOuter p k a N b)
      future (𝓝 V) := by
  refine ⟨_, (past h).congr' ?_⟩
  filter_upwards [Orders.negTop] with b hb
  have j := ref_int p a N hk hb
  unfold Good at h
  have d := h.mono_set (Iic_subset_Iio.mpr hb)
  have w : IntegrableOn (outer p a k e L) (Iic b) := by
    simpa only [sub_add_cancel] using d.add j
  rw [← eval_ref p a N hk hb,← integral_sub w j]
  rfl
end MWZ.CommonOuter
