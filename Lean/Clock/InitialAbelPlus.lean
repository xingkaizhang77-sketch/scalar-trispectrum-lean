module
public import Clock.InitialAlgebra
/-! The quadratic surface has one extra power of time. An integration by
parts reduces its derivative term to shifted frequencies. At a zero shifted
frequency we retain the stronger decay of the counter-rotating amplitude. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def tailPlus (m e ω : ℝ) (F : Wave) (T : ℝ) :=
  weightAt e T * (T:ℂ)^(Δ m+1) * exp (I*(ω:ℂ)*T) * F T

def reduced (m e ω : ℝ) (F : Wave) := tail m e ω (fun T => F T / T)

/-- A residual amplitude can be integrated after one inverse power of
time is factored out. The criterion is linear in the amplitude. -/
def Resid (ω : ℝ) (F : Wave) : Prop :=
  ∀ m : ℝ, (∀ e : ℝ, 0 < e → IntegrableOn (reduced m e ω F) (Ioi 1)) ∧
    Tendsto (fun e => ∫ T in Ioi (1:ℝ), reduced m e ω F T) (𝓝[>] 0) (𝓝 0)

variable {F G : Wave} {ω ν K : ℝ}

theorem Resid.add (h : Resid ω F) (g : Resid ω G) :
    Resid ω (fun T => F T + G T) := by
  intro m
  have v (e : ℝ) : reduced m e ω (fun T => F T + G T) =
      fun T => reduced m e ω F T + reduced m e ω G T := by
    ext T : 1
    simp only [reduced,tail,add_div,mul_add]
  constructor
  · intro e he
    rw [v]
    exact ((h m).1 e he).add ((g m).1 e he)
  have s := (h m).2.add (g m).2
  rw [add_zero] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [v,integral_add ((h m).1 e he) ((g m).1 e he)]

theorem Resid.congr (h : Resid ω F) (he : ∀ T : ℝ, 1 ≤ T → F T = G T) : Resid ω G := by
  intro m
  have k (e : ℝ) : reduced m e ω F =ᵐ[volume.restrict (Ioi (1:ℝ))] reduced m e ω G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [reduced,tail,he t (mem_Ioi.mp ht).le]
  exact ⟨fun e hp => ((h m).1 e hp).congr (k e), (h m).2.congr fun e => integral_congr_ae (k e)⟩

private lemma fast_limit (h : Fast K F) (m : ℝ) (hw : ω ≠ 0) :
    Tendsto (fun e => ∫ t in Ioi (1:ℝ), tail m e ω F t) (𝓝[>] 0) (𝓝 0) := by
  have hK := (norm_nonneg _).trans (h 1 le_rfl).1
  obtain ⟨C,hC⟩ := fast_bound m (abs_pos.mpr hw) hK
  have t : Tendsto (fun e : ℝ => C * Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply squeeze_zero_norm' _ t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with e he hs using hC e ω F he (le_of_lt hs) le_rfl h

private lemma slow_limit (h : Slow K F) (m ω : ℝ) :
    Tendsto (fun e => ∫ t in Ioi (1:ℝ), tail m e ω F t) (𝓝[>] 0) (𝓝 0) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h 1 le_rfl)
  obtain ⟨C,hC⟩ := slow_bound m hK
  have t : Tendsto (fun e : ℝ => C * Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply squeeze_zero_norm' _ t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with e he hs using hC e ω F he (le_of_lt hs) h

private lemma shift (m e ω ν a : ℝ) (f : Wave) :
    reduced m e ω (fun t => exp (I*↑ν*t) * (t:ℂ)^ix a * f t)
      =ᵐ[volume.restrict (Ioi (1:ℝ))] tail (m+a) e (ω+ν) (fun t => f t / t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hn := ofReal_ne_zero.mpr (one_pos.trans (mem_Ioi.mp ht)).ne'
  have k : Δ (m+a) = Δ m + ix a := by unfold Δ ix; push_cast; ring
  simp only [reduced,tail,k,cpow_add _ _ hn,ofReal_add,mul_add,add_mul,exp_add]
  ring

theorem Resid.term (h : ω + ν ≠ 0) (hf : Fast K F) (a : ℝ) :
    Resid ω (fun t => exp (I*↑ν*t) * (t:ℂ)^ix a * F t) := by
  have H : FastFamily 1 1 (fun _ => F) :=
    ⟨K,(norm_nonneg _).trans (hf 1 le_rfl).1,fun _ _ => hf⟩
  obtain ⟨B,_,k⟩ := H.mul FastFamily.inv
  have v : Fast B (fun t => F t / t) := by
    simpa only [div_eq_mul_inv] using k 1 ⟨le_rfl,le_rfl⟩
  intro m
  exact ⟨fun e he => (v.integrable (m+a) _ he).congr (shift m e ω ν a F).symm,
    (fast_limit v (m+a) h).congr fun e => integral_congr_ae (shift m e ω ν a F).symm⟩

theorem Resid.small (hs : Slow K F) (hc : ContinuousOn F (Ici 1)) (ν a : ℝ) :
    Resid ω (fun t => exp (I*↑ν*t) * (t:ℂ)^ix a * F t) := by
  have v : Slow K (fun t => F t / t) := by
    intro t ht
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (one_pos.trans_le ht)]
    exact (div_le_self (norm_nonneg _) ht).trans (hs t ht)
  have c : ContinuousOn (fun t : ℝ => F t / t) (Ici 1) :=
    hc.div continuous_ofReal.continuousOn fun t ht =>
      ofReal_ne_zero.mpr (one_pos.trans_le ht).ne'
  intro m
  exact ⟨fun e he => (v.integrable (m+a) _ he c).congr (shift m e ω ν a F).symm,
    (slow_limit v (m+a) (ω+ν)).congr fun e => integral_congr_ae (shift m e ω ν a F).symm⟩

private lemma plus_norm (m e ω : ℝ) (F : Wave) {T : ℝ} (ht : 0 < T) :
    ‖tailPlus m e ω F T‖ = e^2 * (T^(7/2:ℝ) * Real.exp (-e*T)) * ‖F T‖ := by
  simp only [tailPlus,weightAt,norm_mul,norm_pow,norm_exp,norm_cpow_eq_rpow_re_of_pos ht,
    norm_real,Real.norm_eq_abs,sq_abs,abs_of_pos ht]
  rw [show (7/2:ℝ) = 1 + (3/2+1) by norm_num,Real.rpow_add ht,Real.rpow_one]
  simp [Δ,ix]
  ring_nf; simp

theorem Fast.integrablePlus (h : Fast K F) (m ω : ℝ) {e : ℝ} (he : 0 < e) :
    IntegrableOn (tailPlus m e ω F) (Ioi 1) := by
  have c : ContinuousOn (tailPlus m e ω F) (Ioi 1) := by
    have b : ContinuousOn (fun T : ℝ => (T:ℂ)^(Δ m+1)) (Ioi 1) :=
      continuous_ofReal.continuousOn.cpow_const
        (fun _ h => ofReal_mem_slitPlane.mpr (one_pos.trans (mem_Ioi.mp h)))
    have f : ContinuousOn F (Ioi 1) := fun t ht =>
      (h t (mem_Ioi.mp ht).le).2.1.continuousAt.continuousWithinAt
    exact (((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul b).mul
      (show Continuous (fun T : ℝ => exp (I*(ω:ℂ)*T)) by fun_prop).continuousOn).mul f
  have w : IntegrableOn (fun T : ℝ => T^(7/2:ℝ) * Real.exp (-e*T)) (Ioi 0) := by
    simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ)<7/2 by norm_num) one_pos he
  apply Integrable.mono' (((w.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (e^2)).mul_const K)
    (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht
  have ht' := one_pos.trans (mem_Ioi.mp ht)
  rw [plus_norm _ _ _ _ ht']
  exact mul_le_mul_of_nonneg_left (h T ht.le).1 (by positivity)

private lemma plus_late (h : Fast K F) (m ω : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (tailPlus m e ω F) atTop (𝓝 0) := by
  have t := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7/2) e he).const_mul
    (e^2)).mul_const K
  rw [mul_zero,zero_mul] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [eventually_ge_atTop 1] with T ht
  have ht' := one_pos.trans_le ht
  rw [plus_norm _ _ _ _ ht']
  exact mul_le_mul_of_nonneg_left (h T ht).1 (by positivity)

private lemma plus_deriv (m e ω : ℝ) {T : ℝ} (ht : 0 < T) (h : DifferentiableAt ℝ F T) :
    HasDerivAt (tailPlus m e ω F)
      ((-(e:ℂ) + I*ω) * tailPlus m e ω F T + (Δ m+2)*tail m e ω F T +
        reduced m e ω (fun t => (t:ℂ)^2*deriv F t) T) T := by
  have hn := ofReal_ne_zero.mpr ht.ne'
  have cp := ((hasDerivAt_id' (T:ℂ)).cpow_const (c := Δ m + 1)
    (ofReal_mem_slitPlane.mpr ht)).comp_ofReal
  have dw := ((dreal T).const_mul ((e:ℂ)^2)).mul (((dreal T).const_mul (-(e:ℂ))).cexp)
  apply (((dw.mul cp).mul (((dreal T).const_mul (I*ω)).cexp)).mul h.hasDerivAt).congr_deriv
  simp only [Pi.mul_apply,tailPlus,tail,reduced,weightAt,add_sub_cancel_right,cpow_add _ _ hn,
    cpow_one]
  field_simp
  ring

private lemma plus_eq (h : Fast K F) (m : ℝ) (hw : ω ≠ 0)
    (hd : Resid ω (fun t => (t:ℂ)^2 * deriv F t)) {e : ℝ} (he : 0 < e) :
    (∫ t in Ioi (1:ℝ), tailPlus m e ω F t) =
      (-tailPlus m e ω F 1 - (Δ m+2)*(∫ t in Ioi (1:ℝ), tail m e ω F t) -
        (∫ t in Ioi (1:ℝ), reduced m e ω (fun t => (t:ℂ)^2*deriv F t) t)) /
        (-(e:ℂ)+I*ω) := by
  have i := (h.integrablePlus m ω he).const_mul (-(e:ℂ)+I*ω)
  have j := (h.integrable m ω he).const_mul (Δ m+2)
  have k := (hd m).1 e he
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := tailPlus m e ω F) (a := 1)
    (f' := fun T => (-(e:ℂ)+I*ω)*tailPlus m e ω F T + (Δ m+2)*tail m e ω F T +
      reduced m e ω (fun t => (t:ℂ)^2*deriv F t) T)
    (fun T ht => plus_deriv m e ω (one_pos.trans_le ht) (h T ht).2.1)
    ((i.add j).add k) (plus_late h m ω he)
  erw [integral_add (i.add j) k] at eq
  simp only [Pi.add_apply] at eq
  rw [integral_add i j,integral_const_mul,integral_const_mul,zero_sub] at eq
  have nz : -(e:ℂ)+I*ω ≠ 0 := by
    intro k
    apply hw
    simpa using congrArg im k
  apply (eq_div_iff nz).mpr
  linear_combination eq

theorem Fast.limitPlus (h : Fast K F) (m : ℝ) (hw : ω ≠ 0)
    (hd : Resid ω (fun t => (t:ℂ)^2 * deriv F t)) :
    Tendsto (fun e => ∫ t in Ioi (1:ℝ), tailPlus m e ω F t) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (fun e : ℝ => tailPlus m e ω F 1) := by
    unfold tailPlus weightAt
    fun_prop
  have zero : Tendsto (fun e : ℝ => tailPlus m e ω F 1) (𝓝[>] 0) (𝓝 0) := by
    have k := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [tailPlus,weightAt] using k
  have d : Tendsto (fun e : ℝ => -(e:ℂ)+I*ω) (𝓝[>] 0) (𝓝 (I*ω)) := by
    simpa using (((continuous_ofReal.tendsto 0).neg.add_const (I*(ω:ℂ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have k := ((zero.neg.sub ((fast_limit h m hw).const_mul (Δ m+2))).sub (hd m).2).div d
    (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hw))
  rw [neg_zero,mul_zero,sub_zero,sub_zero,zero_div] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (plus_eq h m hw hd he).symm

end Clock.Bulk.SK.Initial
