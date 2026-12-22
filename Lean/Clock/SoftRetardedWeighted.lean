module
public import Clock.SoftRetardedScale
/-! The soft expansion under an outer time integral. At fixed outer
cutoffs the convergence is uniform. The upper cutoff may reach zero
if the weight times the order-3/2 envelope is integrable. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded

variable (l m : ℝ) (c : ℂ) {P : Wave} {k a : ℝ}

/-- Subtract the nonoscillatory particular solution and normalize
by the dimensional factor in (B.2), before testing against hard legs. -/
def softError (P : Wave) (k t : ℝ) :=
  (rescale k l P t - localTerm (-l) m I (extNorm k) t) / (k:ℂ)^(-(3/2:ℂ)+ix l) -
  power (3/2) t * (c * oscillations k m (BD.g l m) t)

def gap (P : Wave) (t : ℝ) :=
  (P t-localTerm (-l) m I (extNorm 1) t)/power (3/2) t -
  c * oscillations 1 m (BD.g l m) t

private lemma local_scale (hk : 0 < k) {t : ℝ} (ht : t < 0) :
    localTerm (-l) m I (extNorm k) t =
      dilation k l*localTerm (-l) m I (extNorm 1) (k*t) := by
  have kn := ofReal_ne_zero.mpr hk.ne'
  have e : dilation k l * (k:ℂ)^ix (-l) = 1/(k:ℂ)^3 := by
    rw [dilation,← cpow_add _ _ kn,
      show -3+ix l+ix (-l) = -↑(3:ℕ) by unfold ix;push_cast;ring,
      cpow_neg,cpow_natCast,one_div]
  rw [localTerm,localTerm,power_scaled hk ht,← mul_assoc (dilation k l),
    ← mul_assoc (dilation k l),e]
  simp only [weight,extNorm,ofReal_one]
  ring

lemma softError_eq (P : Wave) (hk : 0 < k) {t : ℝ} (ht : t < 0) :
    softError l m c P k t = power (3/2) t * gap l m c P (k*t) := by
  have kn := ofReal_ne_zero.mpr hk.ne'
  have tn := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  have e : (k:ℂ)^(-(3/2:ℂ)+ix l) = dilation k l * (k:ℂ)^(3/2:ℂ) := by
    rw [dilation,← cpow_add _ _ kn]
    congr 1
    ring
  have dn : dilation k l ≠ 0 := cpow_ne_zero_iff.mpr (.inl kn)
  have n : power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr (.inl tn)
  have r : (k:ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl kn)
  rw [softError,rescale,local_scale l m hk ht,e,gap,power_scaled hk ht,oscillations,
    oscillations,neg_one_mul,neg_mul]
  field_simp

lemma near {t : ℝ} (ht : t < 0) :
    Tendsto (fun k : ℝ => k*t) (𝓝[>] 0) future := by
  apply tendsto_nhdsWithin_iff.mpr
  have h := ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).mul_const t
  rw [zero_mul] at h
  refine ⟨h,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using mul_neg_of_pos_of_neg hx ht

theorem soft_limit (hp : reads 1 l m c (BD.g l m) P) {t : ℝ} (ht : t < 0) :
    Tendsto (fun k : ℝ => softError l m c P k t) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (gap l m c P) future (𝓝 0) := hp
  have e := (h.comp (near ht)).const_mul (power (3/2) t)
  rw [mul_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk using (softError_eq l m c P hk ht).symm


lemma gap_cont (hr : Reg P) : Reg (gap l m c P) := by
  have u (z : ℂ) : Reg (power z) :=
    fun t ht => (power_deriv z t ht).continuousAt.continuousWithinAt
  have a : Reg (localTerm (-l) m I (extNorm 1)) := (u (ix (-l))).mul_const _
  have b : Reg (oscillations 1 m (BD.g l m)) := by
    unfold Reg oscillations
    simp only [neg_one_mul]
    exact ((u (ix m)).const_mul _).add ((u (ix (-m))).const_mul _)
  exact ((hr.sub a).div (u (3/2)) fun _ ht =>
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))).sub
      (b.const_mul c)

variable {D : Set ℝ}

private lemma gap_meas (h : temporal P) (hk : 0 < k) (md : MeasurableSet D) (hd : D ⊆ Iio 0) :
    AEStronglyMeasurable (fun t => gap l m c P (k*t)) (volume.restrict D) := by
  obtain ⟨L,r,v⟩ := h
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun s t => gap l m c (L s) (k*t))
  · exact fun s => ((gap_cont l m c (r s)).comp
      (f := fun t => k*t) (continuous_const.mul continuous_id).continuousOn
      (fun _ ht => mul_neg_of_pos_of_neg hk (hd ht))).aestronglyMeasurable md
  · filter_upwards [ae_restrict_mem md] with t ht
    exact (((v (k*t) (mul_neg_of_pos_of_neg hk (hd ht))).sub_const _).div_const _).sub_const _

private lemma bound_one (hp : reads 1 l m c (BD.g l m) P) (ha : a < 0) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ t ∈ Ico a 0, ‖gap l m c P (k*t)‖ ≤ 1 := by
  have e : Tendsto (gap l m c P) future (𝓝 0) := hp
  obtain ⟨r,hr,v⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (e.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)))
  filter_upwards [self_mem_nhdsWithin,(near ha).eventually (Ioo_mem_nhdsLT hr)] with k hk he
  intro t ht
  have g : k*t ∈ Ioo r 0 :=
    ⟨he.1.trans_le (mul_le_mul_of_nonneg_left ht.1 (mem_Ioi.mp hk).le),
      mul_neg_of_pos_of_neg hk ht.2⟩
  exact le_of_lt (v g)

/-- A fixed outer time window and an arbitrary integrable hard kernel
including the order-3/2 envelope. Both limits in this statement are for
the physical soft momentum tending to zero through positive values. -/
theorem weighted_limit (h : temporal P) (hp : reads 1 l m c (BD.g l m) P)
    (ha : a < 0) (md : MeasurableSet D) (hd : D ⊆ Ico a 0)
    (W : Wave) (hw : IntegrableOn (fun t => W t * power (3/2) t) D) :
    (∀ᶠ k : ℝ in 𝓝[>] 0, IntegrableOn (fun t => W t * softError l m c P k t) D) ∧
    Tendsto (fun k => ∫ t in D, W t * softError l m c P k t) (𝓝[>] 0) (𝓝 0) := by
  have j : D ⊆ Iio 0 := fun _ ht => (hd ht).2
  let F := fun k t => W t * softError l m c P k t
  let B := fun t => ‖W t * power (3/2) t‖
  have b : Integrable B (volume.restrict D) := hw.norm
  have meas : ∀ᶠ k : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F k) (volume.restrict D) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    apply (hw.aestronglyMeasurable.mul (gap_meas l m c h hk md j)).congr
    filter_upwards [ae_restrict_mem md] with t ht
    simp only [Pi.mul_apply,F,softError_eq l m c P hk (j ht),mul_assoc]
  have bound : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᵐ t ∂volume.restrict D, ‖F k t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin,bound_one l m c hp ha] with k hk r
    filter_upwards [ae_restrict_mem md] with t ht
    unfold F B
    rw [softError_eq l m c P hk (j ht),← mul_assoc,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (r t (hd ht))
  have e : ∀ᵐ t ∂volume.restrict D, Tendsto (fun k => F k t) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    filter_upwards [ae_restrict_mem md] with t ht
    simpa only [F,mul_zero] using (soft_limit l m c hp (j ht)).const_mul (W t)
  constructor
  · filter_upwards [meas,bound] with k hk he using b.mono' hk he
  · simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence B meas bound b e

end Clock.Bulk.SoftRetarded
