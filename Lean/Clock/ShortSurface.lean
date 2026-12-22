module
public import Clock.Short
public import Clock.ShortMode
public import Clock.InitialSurface
public import Clock.InitialTail
/-! The actual initial surface admits the uniform majorant. The
variation of the second cutoff is confined to absolutely convergent
Green coefficients, even before the Abel limit. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

private theorem monomial_bound {t K R D : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hD : 0 ≤ D) :
    t*Real.sqrt t * ((R^2+D*R/t+D/t^2)*(K*Real.sqrt t) +
      (1/t+R)*(K*Real.sqrt t*(1+t⁻¹))) ≤
      growth (K*((R^2+R)+(D*R+R+1)+(D+1))) t := by
  rw [show t*Real.sqrt t * ((R^2+D*R/t+D/t^2)*(K*Real.sqrt t) +
        (1/t+R)*(K*Real.sqrt t*(1+t⁻¹))) =
        K*((R^2+R)*t^2+(D*R+R+1)*t+(D+1)) by
      field_simp
      ring_nf
      rw [Real.sq_sqrt ht.le]; ring]
  have t₁ : t ≤ 1+t^3 := by
    rcases le_total t 1 with h|h
    · linarith [show 0 ≤ t^3 by positivity]
    linarith [show t^1 ≤ t^3 by exact pow_le_pow_right₀ h (by norm_num)]
  have t₂ : t^2 ≤ 1+t^3 := by
    rcases le_total t 1 with h|h
    · linarith [show t^2 ≤ 1 by exact pow_le_one₀ ht.le h,show 0 ≤ t^3 by positivity]
    linarith [show t^2 ≤ t^3 by exact pow_le_pow_right₀ h (by norm_num)]
  rw [growth,mul_assoc K,add_mul _ _ (1+t^3),add_mul _ _ (1+t^3)]
  apply mul_le_mul_of_nonneg_left _ hK
  apply add_le_add
  · exact add_le_add (mul_le_mul_of_nonneg_left t₂ (by positivity : 0 ≤ R^2+R))
      (mul_le_mul_of_nonneg_left t₁ (by positivity : 0 ≤ D*R+R+1))
  exact le_mul_of_one_le_right (by positivity) (by linarith [show 0 ≤ t^3 by positivity])

variable {r m s : ℝ} {u du : Wave}

private theorem single_bound {x R t K : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hR : x ≤ R)
    (hK : 0 ≤ K) (hs : |s| = 1)
    (hu : ‖H u t‖ ≤ K * Real.sqrt t)
    (hd : ‖J u du t‖ ≤ K * Real.sqrt t * (1 + t⁻¹)) :
    ‖single m x s u du t‖ ≤
      growth (K*((R^2+R)+(‖Δ m-1‖*R+R+1)+(‖Δ m-1‖+1))) t := by
  have pw : ‖(t:ℂ)^(Δ m)‖=t*Real.sqrt t := by
    rw [norm_cpow_eq_rpow_re_of_pos ht,Real.sqrt_eq_rpow,
      show (Δ m).re=1+(1:ℝ)/2 by norm_num [Δ,ix],Real.rpow_add ht,Real.rpow_one]
  have ee : ‖exp (I*x*s*t)‖ = 1 := by simp [norm_exp,mul_re]
  have r0 := hx.trans hR
  have a : ‖(x:ℂ)^2 - (Δ m-1)*I*s*x/t + (Δ m-1)/(t:ℂ)^2‖ ≤
      R^2 + ‖Δ m-1‖*R/t + ‖Δ m-1‖/t^2 := by
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    simp only [norm_pow,norm_mul,norm_div,norm_real,Real.norm_eq_abs,hs,abs_of_pos ht,
      abs_of_nonneg hx,norm_I,mul_one]
    gcongr
  have b : ‖1/(t:ℂ)-I*s*x‖ ≤ 1/t+R := by
    apply (norm_sub_le _ _).trans
    simpa [norm_div,norm_mul,Real.norm_eq_abs,hs,abs_of_pos ht,abs_of_nonneg hx] using hR
  rw [single,norm_mul,norm_mul,pw,ee,mul_one]
  apply le_trans _ (monomial_bound (D := ‖Δ m-1‖) ht hK r0 (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul a hu (norm_nonneg _) (by positivity))
    (mul_le_mul b hd (norm_nonneg _) (by positivity))

lemma single_cont (x s : ℝ) (hu : Free r (Δ m) u du) :
    ContinuousOn (single m x s u du) (Ioi 0) := by
  intro t ht
  have tp := mem_Ioi.mp ht
  have h : ContinuousAt (fun y : ℝ => u (-y)) t :=
    (hu.d _ (neg_lt_zero.mpr tp)).continuousAt.comp (continuousAt_id.neg)
  have d : ContinuousAt (fun y : ℝ => du (-y)) t :=
    (hu.dd _ (neg_lt_zero.mpr tp)).continuousAt.comp (continuousAt_id.neg)
  have e : ContinuousAt (fun y : ℝ => (y:ℂ)^(Δ m)) t :=
    continuous_ofReal.continuousAt.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inl tp))
  apply ContinuousAt.continuousWithinAt
  unfold single H J
  have c := continuous_ofReal.continuousAt (x := t)
  have n := ofReal_ne_zero.mpr tp.ne'
  have cn := continuous_ofReal.continuousAt.comp (continuousAt_id (x := t)).neg
  exact (e.mul (continuousAt_const.mul c).cexp).mul
    ((((continuousAt_const.sub (continuousAt_const.div c n)).add
      (continuousAt_const.div (c.pow 2) (pow_ne_zero 2 n))).mul
        (h.div cn (ofReal_ne_zero.mpr (neg_ne_zero.mpr tp.ne')))).add
    (((continuousAt_const.div c n).sub continuousAt_const).mul
      ((d.div cn (ofReal_ne_zero.mpr (neg_ne_zero.mpr tp.ne'))).sub
        (h.div (c.pow 2) (pow_ne_zero 2 n)))))

variable (l p q : ℝ) (V : Vacuum r m) (hm : m ≠ 0)
include hm

lemma lower_cont (x b : ℝ) (hb : b ≤ 0) :
    ContinuousOn (fun t => lower l p q V x t b) (Ioi 0) :=
  continuousOn_const.mul (((single_cont x 1 V.free).mul
    (fun _ ht => (time_deriv l V.negative V.negData hm ht hb).continuousAt.continuousWithinAt)).sub
    ((single_cont x (-1) V.negative).mul
      (fun _ ht => (time_deriv l V.free V.posData hm ht hb).continuousAt.continuousWithinAt)))

lemma regular_lower (x : ℝ) : Regular (lowerSurface l p q V.kernel x) := by
  intro e a _ ha hs
  have eq : EqOn (sampleAt (lowerSurface l p q V.kernel x) a)
      (fun t => lower l p q V x t (-a)) (uIcc a a⁻¹) := by
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩,lower_eq]
    simp only [neg_neg]
  have hc := (lower_cont l p q V hm x (-a) (neg_nonpos.mpr ha.le)).mono
    (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => pos ha hs ht)
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
    (hc.congr eq)).intervalIntegrable

private lemma single_growth (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hr : 0 < r) (hs : |s|=1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc r (p+q), ∀ t : ℝ, 0 < t →
      ‖single m x s u du t‖ ≤ growth K t := by
  obtain ⟨K,hK,U⟩ := mode_growth hu bd hm
  let R := |p+q|
  have hR : 0 ≤ R := abs_nonneg _
  refine ⟨K*((R^2+R)+(‖Δ m-1‖*R+R+1)+(‖Δ m-1‖+1)),by positivity,?_⟩
  intro x hx t ht
  exact single_bound ht (hr.le.trans hx.1) (hx.2.trans (le_abs_self _)) hK hs
    (U t ht).1 (U t ht).2

private lemma lower_bounds : SurfaceBounds (Icc r (p+q)) (lower l p q V) := by
  obtain ⟨A,hA,a⟩ := single_growth p q hm V.free V.posData V.pos (by norm_num)
  obtain ⟨B,hB,b⟩ := single_growth p q hm V.negative V.negData V.pos (by norm_num)
  let k := 8*((p:ℂ)*q*r)^2 * extNorm p * extNorm q
  refine ⟨lower_cont l p q V hm,?_,?_⟩
  · have hM (w : Wave) : 0 ≤ mass l r w := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨‖k‖ * (A * mass l r V.v + B * mass l r V.u),
      mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg hA (hM _)) (mul_nonneg hB (hM _))),?_⟩
    intro x hx t y ht hy
    rw [lower,norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    rw [norm_mul (single ..),norm_mul (single ..)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (a _ hx t ht)
        (bound l V.negative V.negData hm (neg_lt_zero.mpr ht) hy)
        (norm_nonneg _) (by unfold growth; positivity))
      (mul_le_mul (b _ hx t ht)
        (bound l V.free V.posData hm (neg_lt_zero.mpr ht) hy)
        (norm_nonneg _) (by unfold growth; positivity))) (norm_nonneg _))
    unfold growth k
    exact le_of_eq (by ring)
  intro t ht
  let F := (𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Icc r (p+q))
  have hF : Tendsto (fun z : ℝ × ℝ => -z.1) F future := by
    have e : Tendsto Prod.fst F (𝓝[>] (0:ℝ)) := tendsto_fst
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (e.mono_right nhdsWithin_le_nhds).neg
    filter_upwards [e.eventually self_mem_nhdsWithin] with z hz
    exact neg_lt_zero.mpr hz
  have hS : ∀ᶠ z in F, z.2 ∈ Icc r (p+q) :=
    tendsto_snd.eventually (show ∀ᶠ x in 𝓟 (Icc r (p+q)), x ∈ Icc r (p+q) by simp)
  have each {f g : Wave} {s D : ℝ} (w : ∀ x ∈ Icc r (p+q), ∀ t : ℝ, 0 < t →
      ‖single m x s f g t‖ ≤ growth D t)
      {u du : Wave} {d : ℝ} (hu : Free r (Δ m) u du) (bd : BDData r d u du) :
      Tendsto (fun z : ℝ × ℝ => single m z.2 s f g t *
        (C l r u (-t) 0 - C l r u (-t) (-z.1))) F (𝓝 0) := by
    have j := (((future_limit l hu bd hm (neg_lt_zero.mpr ht)).comp hF).const_sub
      (C l r u (-t) 0)).norm.const_mul (growth D t)
    rw [sub_self,norm_zero,mul_zero] at j
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ j
    filter_upwards [hS] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (w z.2 hz _ ht) (norm_nonneg _)
  have e := ((each a V.negative V.negData).sub (each b V.free V.posData)).const_mul k
  rw [sub_zero,mul_zero] at e
  apply e.congr
  intro z
  unfold lower k
  ring

/-- Taking the cutoff limit at fixed Abel parameter leaves the full
half-line integral. Its difference from the T ≥ 1 tail vanishes uniformly. -/
theorem lower_limit :
    ∃ J : ℝ → Wave, (∀ e : ℝ, 0 < e →
      TendstoUniformlyOn (fun a x => observation (lowerSurface l p q V.kernel x) e a) (J e)
        (𝓝[>] 0) (Icc r (p+q))) ∧
      TendstoUniformlyOn (fun e x => J e x - ∫ T in Ioi (1:ℝ), weightAt e T * lower l p q V x T 0)
        (fun _ => 0) (𝓝[>] 0) (Icc r (p+q)) := by
  obtain ⟨W,a,b⟩ := (lower_bounds l p q V hm).means
  refine ⟨W,?_,b⟩
  intro e he
  apply (a e he).congr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with y hy hs
  intro x _
  apply average_ext e y hy hs
  intro t ht
  rw [sampleAt,dite_eq_left ⟨hy,ht⟩,lower_eq]
  simp only [neg_neg]

/-- Vanishing of the combined initial surface, uniformly through x = r. -/
theorem lower_zero :
    ∃ J : ℝ → Wave, (∀ e : ℝ, 0 < e →
      TendstoUniformlyOn (fun a x => observation (lowerSurface l p q V.kernel x) e a) (J e)
        (𝓝[>] 0) (Icc r (p+q))) ∧
      TendstoUniformlyOn J (fun _ => 0) (𝓝[>] 0) (Icc r (p+q)) := by
  obtain ⟨W,a,b⟩ := lower_limit l p q V hm
  have c := lower_tail l p q V hm
  refine ⟨W,a,?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at b c ⊢
  intro ε hε
  filter_upwards [b _ (half_pos hε), c _ (half_pos hε)] with e h₁ h₂
  intro x hx
  have u := h₁ x hx
  have v := h₂ x hx
  rw [dist_zero_left] at u v ⊢
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add u v).trans_eq (add_halves _))

end Clock.Bulk.SK.Initial
