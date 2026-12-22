module
public import Clock.AbelAverage
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Uniform Abel bounds for the oscillating and counter-rotating terms
at the initial endpoint. Combine the damping and the carrier frequency
before integrating by parts. This needs only one amplitude derivative. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def Fast (K : ℝ) (F : Wave) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ‖F T‖ ≤ K ∧ DifferentiableAt ℝ F T ∧ ‖deriv F T‖ ≤ K / T^2

def Slow (K : ℝ) (F : Wave) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ‖F T‖ ≤ K / T^2

def tail (m e ω : ℝ) (F : Wave) (T : ℝ) :=
  weightAt e T * (T:ℂ)^(Δ m) * exp (I*(ω:ℂ)*T) * F T

private def pole (e ω : ℝ) := -(e:ℂ) + I*ω

private def base (m e ω T : ℝ) :=
  (e:ℂ)^2 * (T:ℂ)^(Δ m - 1) * exp (pole e ω * T)

private def env (e a T : ℝ) := e^2 * (T^a * Real.exp (-e*T))

private lemma base_norm (m e ω : ℝ) {T : ℝ} (h : 0 < T) :
    ‖base m e ω T‖ = env e (1/2) T := by
  simp only [base,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,
    norm_cpow_eq_rpow_re_of_pos h,norm_exp]
  simp [env,pole,Δ,ix,mul_assoc]
  norm_num

private lemma tail_base (m e ω : ℝ) (F : Wave) {T : ℝ} (h : 0 < T) :
    tail m e ω F T = base m e ω T * ((T:ℂ)^2*F T) := by
  have hn := ofReal_ne_zero.mpr h.ne'
  unfold tail weightAt base pole
  rw [cpow_sub _ _ hn,cpow_one,add_mul,exp_add]
  field_simp

private lemma env_int {e a : ℝ} (he : 0 < e) (ha : -1 < a) :
    IntegrableOn (env e a) (Ioi 0) := by
  unfold env
  simpa [IntegrableOn] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos he).const_mul (e^2)

private lemma base_sq_norm (m e ω : ℝ) {T : ℝ} (h : 0 < T) :
    ‖base m e ω T‖ * T^2 = env e (5/2) T := by
  rw [base_norm _ _ _ h]
  unfold env
  rw [show (5/2:ℝ) = 1/2 + 2 by norm_num, Real.rpow_add h, Real.rpow_two]
  ring

private lemma tail_integrable {K : ℝ} {F : Wave} (m ω : ℝ) {e : ℝ} (he : 0 < e)
    (hc : ContinuousOn F (Ici 1)) (hf : ∀ T : ℝ, 1 ≤ T → ‖F T‖ ≤ K) :
    IntegrableOn (tail m e ω F) (Ioi 1) := by
  have h : ContinuousOn (tail m e ω F) (Ioi 1) := by
    have c : ContinuousOn (fun T : ℝ => (T:ℂ)^(Δ m)) (Ioi 1) :=
      continuous_ofReal.continuousOn.cpow_const
        (fun _ h => ofReal_mem_slitPlane.mpr (one_pos.trans (mem_Ioi.mp h)))
    exact (((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).mul
      (show Continuous (fun T : ℝ => exp (I*(ω:ℂ)*T)) by fun_prop).continuousOn).mul
        (hc.mono Ioi_subset_Ici_self)
  apply Integrable.mono' (((env_int he (show (-1:ℝ) < 5/2 by norm_num)).mono_set
    (Ioi_subset_Ioi zero_le_one)).mul_const K) (h.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht
  have hT := one_pos.trans (mem_Ioi.mp ht)
  rw [tail_base _ _ _ _ hT, norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_pos hT,← mul_assoc,base_sq_norm _ _ _ hT]
  exact mul_le_mul_of_nonneg_left (hf T ht.le) (by unfold env; positivity)

theorem Fast.integrable {K : ℝ} {F : Wave} (h : Fast K F) (m ω : ℝ) {e : ℝ} (he : 0 < e) :
    IntegrableOn (tail m e ω F) (Ioi 1) := by
  exact tail_integrable m ω he
    (fun T ht => (h T ht).2.1.continuousAt.continuousWithinAt) (fun T ht => (h T ht).1)

theorem Slow.integrable {K : ℝ} {F : Wave} (h : Slow K F) (m ω : ℝ) {e : ℝ} (he : 0 < e)
    (hc : ContinuousOn F (Ici 1)) : IntegrableOn (tail m e ω F) (Ioi 1) := by
  apply tail_integrable m ω he hc (K := K)
  intro T ht
  have k : 0 ≤ K := by simpa using (norm_nonneg _).trans (h 1 le_rfl)
  exact (h T ht).trans (div_le_self k (by nlinarith))

private lemma env_integral {e : ℝ} (he : 0 < e) :
    (∫ T in Ioi (0:ℝ), env e (1/2) T) = Real.Gamma (3/2) * Real.sqrt e := by
  unfold env
  rw [integral_const_mul]
  have g := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 3/2 by norm_num) he
  simp only [show (3/2:ℝ) - 1 = 1/2 by norm_num,← neg_mul] at g
  rw [g,one_div,Real.inv_rpow he.le,← mul_assoc,← div_eq_mul_inv,Real.sqrt_eq_rpow]
  rw [← Real.rpow_two e,← Real.rpow_sub he,show (2:ℝ)-3/2 = 1/2 by norm_num,mul_comm]

private lemma residual_bound {e D : ℝ} {R : Wave} (he : 0 < e) (hD : 0 ≤ D)
    (h : ∀ T : ℝ, 1 ≤ T → ‖R T‖ ≤ env e (1/2) T * D) :
    ‖∫ T in Ioi (1:ℝ), R T‖ ≤ (Real.Gamma (3/2) * D) * Real.sqrt e := by
  have i := env_int he (show (-1:ℝ) < 1/2 by norm_num)
  apply (norm_integral_le_of_norm_le ((i.mono_set (Ioi_subset_Ioi zero_le_one)).mul_const D)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht using h T ht.le)).trans
  rw [integral_mul_const,mul_right_comm _ D,← env_integral he]
  refine mul_le_mul_of_nonneg_right (setIntegral_mono_set i ?_ ?_) hD
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht
    change 0 ≤ env e (1/2) T
    have := mem_Ioi.mp ht
    unfold env
    positivity
  · exact Eventually.of_forall (fun _ ht => one_pos.trans (mem_Ioi.mp ht))

theorem slow_bound (m : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ (e ω : ℝ) (F : Wave), 0 < e → e ≤ 1 → Slow K F →
      ‖∫ T in Ioi (1:ℝ), tail m e ω F T‖ ≤ C * Real.sqrt e := by
  refine ⟨Real.Gamma (3/2) * K, fun e ω F he _ h => residual_bound he hK ?_⟩
  intro T ht
  have hT := one_pos.trans_le ht
  rw [tail_base _ _ _ _ hT,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_pos hT,← base_norm m e ω hT]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (h T ht)

private def poly (m : ℝ) (v : ℂ) (T : ℝ) :=
  v*T*((T:ℂ) - (Δ m+1)*v)

private def prim (m e ω : ℝ) (F : Wave) (T : ℝ) :=
  base m e ω T * poly m (pole e ω)⁻¹ T * F T

private def error (m e ω : ℝ) (F : Wave) (T : ℝ) :=
  let v := (pole e ω)⁻¹
  base m e ω T * (poly m v T * deriv F T - Δ m*(Δ m+1)*v^2*F T)

private lemma primitive_deriv (m e ω : ℝ) {F : Wave} {T : ℝ}
    (h : 0 < T) (hF : DifferentiableAt ℝ F T) (hp : pole e ω ≠ 0) :
    HasDerivAt (prim m e ω F) (tail m e ω F T + error m e ω F T) T := by
  let v := (pole e ω)⁻¹
  have hn := ofReal_ne_zero.mpr h.ne'
  have cp := ((hasDerivAt_id' (T:ℂ)).cpow_const (c := Δ m - 1)
    (ofReal_mem_slitPlane.mpr h)).comp_ofReal
  have db := (cp.const_mul ((e:ℂ)^2)).mul (((dreal T).const_mul (pole e ω)).cexp)
  have dp := ((dreal T).const_mul v).mul ((dreal T).sub_const ((Δ m+1)*v))
  apply ((db.mul dp).mul hF.hasDerivAt).congr_deriv
  rw [tail_base _ _ _ _ h]
  simp only [Pi.mul_apply,error,base,poly,v,cpow_sub _ 1 hn,cpow_one]
  field_simp
  ring

private def coeff (m r : ℝ) := r⁻¹ * (1 + ‖Δ m+1‖ * r⁻¹)
private def residue (m r K : ℝ) :=
  coeff m r * K + ‖Δ m*(Δ m+1)‖ * (r⁻¹)^2 * K

private lemma coeff_nn (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ coeff m r := by
  unfold coeff
  positivity

private lemma poly_bound (m : ℝ) {r T : ℝ} {v : ℂ} (hr : 0 < r)
    (hv : ‖v‖ ≤ r⁻¹) (hT : 1 ≤ T) :
    ‖poly m v T‖ ≤ coeff m r * T^2 := by
  have ht := one_pos.trans_le hT
  unfold poly coeff
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have t : ‖(T:ℂ) - (Δ m+1)*v‖ ≤ T * (1 + ‖Δ m+1‖ * r⁻¹) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_add,mul_one]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) hT))
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hv ht.le) t (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

private lemma error_norm (m : ℝ) {e ω r K T : ℝ} {F : Wave} (hr : 0 < r)
    (hv : ‖(pole e ω)⁻¹‖ ≤ r⁻¹) (hF : Fast K F) (hT : 1 ≤ T) :
    ‖error m e ω F T‖ ≤ env e (1/2) T * residue m r K := by
  have ht := one_pos.trans_le hT
  obtain ⟨h,_,d⟩ := hF T hT
  have c := coeff_nn m hr
  unfold error
  rw [norm_mul,← base_norm m e ω ht]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_pow]
  apply add_le_add
  · calc
      _ ≤ (coeff m r * T^2) * (K / T^2) :=
        mul_le_mul (poly_bound m hr hv hT) d (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (norm_nonneg _)) h (norm_nonneg _) (by positivity)

private lemma prim_norm (m : ℝ) {e ω r K T : ℝ} {F : Wave} (hr : 0 < r)
    (hv : ‖(pole e ω)⁻¹‖ ≤ r⁻¹) (hF : Fast K F) (hT : 1 ≤ T) :
    ‖prim m e ω F T‖ ≤ env e (5/2) T * (coeff m r * K) := by
  have ht := one_pos.trans_le hT
  have c := coeff_nn m hr
  rw [prim,norm_mul,norm_mul,← base_sq_norm m e ω ht]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (poly_bound m hr hv hT) (norm_nonneg _))
    (hF T hT).1 (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

private lemma prim_late (m : ℝ) {e ω r K : ℝ} {F : Wave} (he : 0 < e) (hr : 0 < r)
    (hv : ‖(pole e ω)⁻¹‖ ≤ r⁻¹) (hF : Fast K F) :
    Tendsto (prim m e ω F) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/2) e he).const_mul
    (e^2)).mul_const (coeff m r * K)
  rw [mul_zero,zero_mul] at h
  exact squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop 1] with T ht using prim_norm m hr hv hF ht) h

private lemma error_int (m : ℝ) {e ω r K : ℝ} {F : Wave} (he : 0 < e) (hr : 0 < r)
    (hv : ‖(pole e ω)⁻¹‖ ≤ r⁻¹) (hF : Fast K F) :
    IntegrableOn (error m e ω F) (Ioi 1) := by
  have c : ContinuousOn (base m e ω) (Ioi 1) :=
    (continuousOn_const.mul (continuous_ofReal.continuousOn.cpow_const
      (fun _ h => ofReal_mem_slitPlane.mpr (one_pos.trans (mem_Ioi.mp h))))).mul
      (show Continuous (fun x : ℝ => exp (pole e ω * x)) by fun_prop).continuousOn
  have p : Continuous (poly m (pole e ω)⁻¹) := by unfold poly; fun_prop
  have f : ContinuousOn F (Ioi 1) :=
    fun T h => (hF T (mem_Ioi.mp h).le).2.1.continuousAt.continuousWithinAt
  apply Integrable.mono' (((env_int he (show (-1:ℝ)<1/2 by norm_num)).mono_set
    (Ioi_subset_Ioi zero_le_one)).mul_const (residue m r K))
  · exact (c.aestronglyMeasurable measurableSet_Ioi).mul
      ((p.aestronglyMeasurable.mul (measurable_deriv F).aestronglyMeasurable).sub
        (aestronglyMeasurable_const.mul (f.aestronglyMeasurable measurableSet_Ioi)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht using
      error_norm m hr hv hF ht.le

/-- Uniform over all frequencies separated from zero. The constant depends
on the mass, the frequency gap and the amplitude bounds only. -/
theorem fast_bound (m : ℝ) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ (e ω : ℝ) (F : Wave), 0 < e → e ≤ 1 → r ≤ |ω| → Fast K F →
      ‖∫ T in Ioi (1:ℝ), tail m e ω F T‖ ≤ C * Real.sqrt e := by
  refine ⟨coeff m r * K + Real.Gamma (3/2) * residue m r K, ?_⟩
  intro e ω F he hs hw hF
  have hp : r ≤ ‖pole e ω‖ := hw.trans (by simpa [pole] using abs_im_le_norm (pole e ω))
  have hv : ‖(pole e ω)⁻¹‖ ≤ r⁻¹ := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hr hp
  have nz := norm_pos_iff.mp (hr.trans_le hp)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := prim m e ω F) (f' := fun T => tail m e ω F T + error m e ω F T) (a := 1)
    (fun T ht => primitive_deriv m e ω (one_pos.trans_le ht) (hF T ht).2.1 nz)
    ((hF.integrable m ω he).add (error_int m he hr hv hF)) (prim_late m he hr hv hF)
  rw [integral_add (hF.integrable m ω he) (error_int m he hr hv hF),zero_sub] at eq
  rw [eq_sub_of_add_eq eq,add_mul]
  have c := coeff_nn m hr
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add
  · apply (prim_norm m hr hv hF le_rfl).trans
    rw [mul_comm _ (Real.sqrt e)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [env,Real.one_rpow,one_mul,mul_one]
    have t : e^2 ≤ Real.sqrt e := by
      rw [Real.le_sqrt (by positivity) he.le]
      have t3 : e^3 ≤ 1 := pow_le_one₀ he.le hs
      nlinarith [mul_le_mul_of_nonneg_left t3 he.le]
    exact (mul_le_of_le_one_right (sq_nonneg e) (Real.exp_le_one_iff.mpr (by linarith))).trans t
  · exact residual_bound he (by unfold residue; positivity) (fun _ => error_norm m hr hv hF)

variable {X : Type*} {S : Set X}

/-- Use a common square-root bound to pass to the uniform Abel limit. -/
theorem uniform_of_sqrt {G : ℝ → X → ℂ} {C : ℝ}
    (h : ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ x ∈ S, ‖G e x‖ ≤ C * Real.sqrt e) :
    TendstoUniformlyOn G (fun _ => 0) (𝓝[>] 0) S := by
  have t : Tendsto (fun e : ℝ => C * Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    t.eventually (gt_mem_nhds hε)] with e he hs ht x hx
  rw [dist_zero_left]
  exact (h e he (le_of_lt hs) x hx).trans_lt ht

theorem fast_uniform (m : ℝ) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    {ω : X → ℝ} {F : X → Wave} (hw : ∀ x ∈ S, r ≤ |ω x|) (hF : ∀ x ∈ S, Fast K (F x)) :
    TendstoUniformlyOn (fun e x => ∫ T in Ioi (1:ℝ), tail m e (ω x) (F x) T)
      (fun _ => 0) (𝓝[>] 0) S := by
  obtain ⟨C,h⟩ := fast_bound m hr hK
  exact uniform_of_sqrt (C := C) fun e he hs x hx => h e _ _ he hs (hw x hx) (hF x hx)

theorem slow_uniform (m : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ω : X → ℝ) {F : X → Wave} (hF : ∀ x ∈ S, Slow K (F x)) :
    TendstoUniformlyOn (fun e x => ∫ T in Ioi (1:ℝ), tail m e (ω x) (F x) T)
      (fun _ => 0) (𝓝[>] 0) S := by
  obtain ⟨C,h⟩ := slow_bound m hK
  exact uniform_of_sqrt (C := C) fun e he hs x hx => h e _ _ he hs (hF x hx)

end Clock.Bulk.SK.Initial
