module
public import Clock.SoftRetardedPast
/-! A global envelope for the soft remainder. This permits hard weights
on the whole half-axis, including an Abel regulator in the past. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded

variable (l m : ℝ) (c : ℂ) {P : Wave}

private lemma early_power (h : linearGrowth P) :
    pastBound (fun t => P t / power (3/2) t) := by
  have e : pastBound (fun t : ℝ => (t:ℂ)/power (3/2) t) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_lt_atBot (-1:ℝ)] with t ht
    have n : 0 < -t := by linarith
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : t < 0),
      power,norm_cpow_eq_rpow_re_of_pos n,norm_one,one_mul,
      div_le_one (Real.rpow_pos_of_pos n _)]
    exact Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have a := h.2.mul e
  simp only [one_mul] at a
  apply a.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_lt_atBot 0] with t ht
  have n := ofReal_ne_zero.mpr ht.ne
  field_simp

private lemma early_phase (r : ℝ) :
    pastBound (fun t : ℝ => (↑(-1*t:ℝ):ℂ)^ix r) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [neg_one_mul,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
  simp [ix]

private lemma early_gap (h : linearGrowth P) : pastBound (gap l m c P) :=
  (early_power (h.sub (grow_local (k := 1) (m := m) l))).sub
    ((((early_phase m).const_mul_left (BD.g l m m)).add
      ((early_phase (-m)).const_mul_left (BD.g l m (-m)))).const_mul_left c)

lemma gap_bound (h : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P) :
    ∃ B : ℝ, ∀ t : ℝ, t < 0 → ‖gap l m c P t‖ ≤ B := by
  have e : Tendsto (gap l m c P) future (𝓝 0) := hp
  obtain ⟨b,hb,q⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (e.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)))
  obtain ⟨C,_,p⟩ := (early_gap l m c h).exists_pos
  obtain ⟨a,r⟩ := eventually_atBot.1 p.bound
  have t : Icc a b ⊆ Iio 0 := fun _ hx => lt_of_le_of_lt hx.2 hb
  obtain ⟨D,d⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((gap_cont l m c h.1).mono t)
  refine ⟨max 1 (max C D),fun x hx => ?_⟩
  rcases le_or_gt x b with hb|hb
  · apply le_max_of_le_right
    rcases le_or_gt x a with ha|ha
    · apply le_max_of_le_left
      simpa using r x ha
    exact le_max_of_le_right (d x ⟨ha.le,hb⟩)
  exact le_max_of_le_left (le_of_lt (q ⟨hb,hx⟩))


/-- For any hard weight integrable against the clock envelope, the
physical k → 0 limit is valid inside the integral, even at past
infinity. No truncation or k-dependent bound on the past is needed. -/
theorem global_limit (h : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P)
    {D : Set ℝ} (md : MeasurableSet D) (hd : D ⊆ Iio 0)
    (W : Wave) (hw : IntegrableOn (fun t => W t * power (3/2) t) D) :
    (∀ k : ℝ, 0 < k → IntegrableOn (fun t => W t * softError l m c P k t) D) ∧
    Tendsto (fun k => ∫ t in D, W t * softError l m c P k t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,r⟩ := gap_bound l m c h hp
  let F := fun k t => W t * softError l m c P k t
  let B := fun t => ‖W t * power (3/2) t‖ * C
  have b : Integrable B (volume.restrict D) := hw.norm.mul_const C
  have meas (k : ℝ) (hk : 0 < k) : AEStronglyMeasurable (F k) (volume.restrict D) := by
    have v : ContinuousOn (fun t => gap l m c P (k*t)) D :=
      (gap_cont l m c h.1).comp (f := fun t => k*t)
        (continuous_const.mul continuous_id).continuousOn (fun _ ht => mul_neg_of_pos_of_neg hk (hd ht))
    apply (hw.aestronglyMeasurable.mul (v.aestronglyMeasurable md)).congr
    filter_upwards [ae_restrict_mem md] with t ht
    simp only [Pi.mul_apply,F,softError_eq l m c P hk (hd ht),mul_assoc]
  have bound (k : ℝ) (hk : 0 < k) : ∀ᵐ t ∂volume.restrict D, ‖F k t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem md] with t ht
    unfold F B
    rw [softError_eq l m c P hk (hd ht),← mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left (r _ (mul_neg_of_pos_of_neg hk (hd ht))) (norm_nonneg _)
  have e : ∀ᵐ t ∂volume.restrict D, Tendsto (fun k => F k t) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    filter_upwards [ae_restrict_mem md] with t ht
    simpa only [F,mul_zero] using (soft_limit l m c hp (hd ht)).const_mul (W t)
  refine ⟨fun k hk => b.mono' (meas k hk) (bound k hk),?_⟩
  have y : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence B (y.mono meas) (y.mono bound) b e

/-- Both ordered soft lines and the dimensional rescaling for all
physical k. Each line satisfies the hypotheses of `global_limit`. -/
theorem physical_lines (hl : 0 < l) (hm : m ≠ 0) :
    ∃ P Q : Wave, linearGrowth P ∧ linearGrowth Q ∧
      reads 1 l m c (BD.g l m) P ∧ reads 1 l m c (BD.g l m) Q ∧
      ∀ {k : ℝ} (H : Vacuum k m) {ι : Type} {f : Filter ι} (C : ι → Cutoffs),
        Tendsto (fun i => (C i).a) f atBot → Tendsto (fun i => (C i).b) f future →
        ∀ x : ℝ, x < 0 →
        let F := total k l m c (-1) (by norm_num)
        let G := total k l m c 1 (by norm_num)
        Tendsto (fun i => plus H.kernel (C i).a (C i).b F G x) f (𝓝 (rescale k l P x)) ∧
        Tendsto (fun i => minus H.kernel (C i).a (C i).b F G x) f (𝓝 (rescale k l Q x)) := by
  obtain ⟨P,Q,_,_,p,q,w⟩ := physical_soft_limit l m c hl hm
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have b : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  let V := BD.Schlafli.vacuum one_pos hm
  have e := w V path (a.comp path_limit) (b.comp path_limit)
  simp only [rescale,dilation,ofReal_one,one_cpow,one_mul] at e
  obtain ⟨r,s⟩ := grow_line V l c hm (F := P) (G := Q) e
  exact ⟨P,Q,r,s,p,q,w⟩

end Clock.Bulk.SoftRetarded
