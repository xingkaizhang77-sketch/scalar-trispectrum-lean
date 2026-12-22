module
public import Clock.BDModeRemainder
/-! Soft momentum expansion of a full heavy Wightman contraction under
the two time integrals. The measure can restrict the times to two
different windows or impose ordering. An L¹ weight can include the
external legs, scale factors and the in-in sign at each vertex. -/
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

/-- Both powers in (3.9), including the common time-dependent factor. -/
def approxMode (k m : ℝ) : Wave :=
  fun t => Bulk.power (3/2) t * leading m (-k*t)

/-- The positive-frequency contraction, with the soft momentum already
included in each mode. -/
def contraction (u : Wave) (t : ℝ × ℝ) := u t.1 * conj (u t.2)

def pairIntegral (μ : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (u : Wave) :=
  ∫ t, w t * contraction u t ∂μ

variable {m L k t : ℝ}

private lemma leading_norm (m : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖leading m x‖ ≤ ‖late m‖ + ‖late (-m)‖ := by
  apply (norm_add_le _ _).trans
  simp [norm_cpow_eq_rpow_re_of_pos hx,ix]

private lemma uniform_mode (hm : m ≠ 0) (hL : 0 < L) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (-L) 0,
      ‖mode k m t - approxMode k m t‖ ≤ A*k^2 ∧
      ‖mode k m t‖ ≤ B ∧ ‖approxMode k m t‖ ≤ B := by
  obtain ⟨C,hC,hb⟩ := (quadratic_error hm).exists_pos
  obtain ⟨δ,hδ,b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb.bound
  let P := L^((3:ℝ)/2)
  let A := P*(C*L^2)
  let B := P*(‖late m‖+‖late (-m)‖)
  have hp : 0 ≤ P := by unfold P;positivity
  have ha : 0 ≤ A := by unfold A;positivity
  have hb : 0 ≤ B := by unfold B;positivity
  refine ⟨A,A+B,ha,add_nonneg ha hb,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mem_Ioi.mp hδ) hL),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with k hk h1
  intro t ht
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk.1) ht.2
  have y : -t ≤ L := by linarith [ht.1]
  have z : -k*t ≤ k*L := by
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left y hk.1.le
  have c : ‖Bulk.power (3/2) t‖ ≤ P := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht.2)]
    norm_num
    exact Real.rpow_le_rpow (neg_pos.mpr ht.2).le y (by norm_num)
  have d : ‖approxMode k m t‖ ≤ B := by
    rw [approxMode,norm_mul]
    exact mul_le_mul c (leading_norm m p) (norm_nonneg _) hp
  have e : ‖mode k m t - approxMode k m t‖ ≤ A*k^2 := by
    have g : ‖outgoing m (-k*t)-leading m (-k*t)‖ ≤ C*‖(-k*t)^2‖ :=
      b (show -k*t ∈ Ioo 0 δ from ⟨p,z.trans_lt ((lt_div_iff₀ hL).mp hk.2)⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at g
    rw [mode,approxMode,← mul_sub,norm_mul]
    apply (mul_le_mul c (g.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.le z 2) hC.le)) (norm_nonneg _) hp).trans
    exact le_of_eq (by unfold A;ring)
  refine ⟨e,?_,d.trans (le_add_of_nonneg_left ha)⟩
  apply (norm_le_norm_sub_add _ (approxMode k m t)).trans
  exact add_le_add (e.trans (mul_le_of_le_one_right ha
    (pow_le_one₀ h1.1.le h1.2.le))) d


private lemma approx_cont (m : ℝ) (hk : 0 < k) :
    ContinuousOn (approxMode k m) (Iio 0) := by
  intro t ht
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) (mem_Iio.mp ht)
  have d (y : ℝ) : ContinuousAt (fun t : ℝ => late y*(↑(-k*t:ℝ):ℂ)^ix y) t :=
    continuousAt_const.mul ((show ContinuousAt (fun t : ℝ => (↑(-k*t:ℝ):ℂ)) t by fun_prop).cpow
      continuousAt_const (mem_slitPlane_iff.mpr (.inl p)))
  exact ((Bulk.power_deriv (3/2) t ht).continuousAt.mul ((d m).add (d (-m)))).continuousWithinAt

variable {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}

private lemma pair_int
    (hμ : ∀ᵐ t ∂μ, t.1 ∈ Ico (-L) 0 ∧ t.2 ∈ Ico (-L) 0) (hw : Integrable w μ)
    {B : ℝ} {u : Wave} (hc : ContinuousOn u (Iio 0)) (hb : ∀ t ∈ Ico (-L) 0, ‖u t‖ ≤ B) :
    Integrable (fun t => w t * contraction u t) μ := by
  apply hw.mul_bdd (c := B*B)
  · let S := (Ico (-L) 0) ×ˢ (Ico (-L) 0)
    have c : ContinuousOn (contraction u) S :=
      (hc.comp continuousOn_fst (fun _ (ht : _ ∈ S) => ht.1.2)).mul
        (hc.comp continuousOn_snd (fun _ (ht : _ ∈ S) => ht.2.2)).star
    rw [← Measure.restrict_eq_self_of_ae_mem (s := S) hμ]
    exact c.aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ico)
  filter_upwards [hμ] with t ht
  rw [contraction,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (hb _ ht.1) (hb _ ht.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hb _ ht.1))

private lemma pair_est {A B : ℝ} {u v : Wave} (hb : 0 ≤ B)
    (he : ∀ t ∈ Ico (-L) 0, ‖u t-v t‖ ≤ A*k^2 ∧ ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B)
    {t : ℝ × ℝ} (ht : t.1 ∈ Ico (-L) 0 ∧ t.2 ∈ Ico (-L) 0) :
    ‖contraction u t - contraction v t‖ ≤ (2*A*B)*k^2 := by
  obtain ⟨e,f,_⟩ := he _ ht.1
  obtain ⟨g,_,j⟩ := he _ ht.2
  rw [contraction,contraction,show u t.1*conj (u t.2)-v t.1*conj (v t.2) =
    u t.1*conj (u t.2-v t.2)+(u t.1-v t.1)*conj (v t.2) by rw [map_sub];ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,RCLike.norm_conj]
  apply (add_le_add (mul_le_mul f g (norm_nonneg _) hb)
    (mul_le_mul e j (norm_nonneg _) ((norm_nonneg _).trans e))).trans
  exact le_of_eq (by ring)

/-- On two finite past windows, replacing the full massive contraction by
the product of (3.9) changes the integral by O(k²). The two times can
be correlated, and all four products of the late powers are retained. -/
theorem window_error (hm : m ≠ 0) (hL : 0 < L)
    (hμ : ∀ᵐ t ∂μ, t.1 ∈ Ico (-L) 0 ∧ t.2 ∈ Ico (-L) 0) (hw : Integrable w μ)
    {u du : ℝ → Wave} (hf : ∀ k : ℝ, 0 < k → InIn.Free k (Δ m) (u k) (du k))
    (hp : ∀ k : ℝ, 0 < k → Tendsto (fun x : ℝ => u k x/x * exp (ix k*x))
      atBot (𝓝 (Bulk.incomingNorm k))) :
    (fun k : ℝ => pairIntegral μ w (u k) - pairIntegral μ w (approxMode k m))
      =O[𝓝[>] 0] fun k : ℝ => k^2 := by
  obtain ⟨A,B,_,hb,he⟩ := uniform_mode hm hL
  apply IsBigO.of_bound ((∫ t, ‖w t‖ ∂μ)*(2*A*B))
  filter_upwards [he,self_mem_nhdsWithin] with k hk hk'
  have e := (mode_eq hk' hm (hf k hk') (hp k hk')).1
  have j (t : ℝ) (ht : t ∈ Ico (-L) 0) :
      ‖u k t-approxMode k m t‖ ≤ A*k^2 ∧ ‖u k t‖ ≤ B ∧ ‖approxMode k m t‖ ≤ B := by
    rw [e ht.2]
    exact hk _ ht
  have c : ContinuousOn (u k) (Iio 0) :=
    fun _ ht => ((hf k hk').d _ ht).continuousAt.continuousWithinAt
  have i := pair_int hμ hw c (fun _ ht => (j _ ht).2.1)
  have o := pair_int hμ hw (approx_cont m hk') (fun _ ht => (j _ ht).2.2)
  rw [pairIntegral,pairIntegral,← integral_sub i o,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (norm_integral_le_of_norm_le (hw.norm.mul_const (2*A*B*k^2)) ?_).trans ?_
  · filter_upwards [hμ] with t ht
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (pair_est hb j ht) (norm_nonneg _)
  · rw [integral_mul_const,← mul_assoc]



/-- The reduced heavy mode is bounded on the entire positive axis. -/
theorem global_bound (hm : m ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ‖outgoing m x‖ ≤ C ∧ ‖leading m x‖ ≤ C := by
  obtain ⟨a,h⟩ := small_bound m
  obtain ⟨b,j⟩ := large_bound m hm
  let C := ‖factor‖*(|a|+|b|) + (‖late m‖+‖late (-m)‖)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro x hx
  have e : (edge x).re = 0 := by simp [edge]
  have q : ‖continuation m (edge x)‖ ≤ |a|+|b| := by
    by_cases r : ‖edge x‖ ≤ 1
    · exact (h _ e.ge (slitPlane_ne_zero (edge_slit hx)) r).trans
        ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have l : 1 ≤ Real.sqrt (2*‖edge x‖) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ 2*‖edge x‖ by linarith)
    have t : Real.sqrt (2*‖edge x‖)*‖continuation m (edge x)‖ ≤ b := by
      have lim : Tendsto (fun ε : ℝ => (ε:ℂ)+edge x) (𝓝[>] 0)
          (𝓝[rightSide] (edge x)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using ((continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge x)
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          simpa [rightSide,e] using (mem_Ioi.mp hε).le
      have p := (tendsto_nhdsWithin_iff.mp lim).1.norm
      apply le_of_tendsto ((p.const_mul 2).sqrt.mul
        (((continuation_cont m (edge_slit hx)).tendsto.comp lim).norm))
      filter_upwards [self_mem_nhdsWithin,p.eventually
        (lt_mem_nhds (by linarith : 1/2 < ‖edge x‖))] with ε hε hε'
      rw [Function.comp_apply]
      exact j _ (by simpa [e] using mem_Ioi.mp hε) hε'.le
    exact (le_mul_of_one_le_left (norm_nonneg _) l).trans
      (t.trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg _))))
  constructor
  · rw [outgoing,norm_mul]
    exact (mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (leading_norm m hx).trans (le_add_of_nonneg_left (by positivity))


def momentWeight (w : ℝ × ℝ → ℂ) (t : ℝ × ℝ) :=
  ‖w t‖ * ‖Bulk.power (3/2) t.1‖ * ‖Bulk.power (3/2) t.2‖

private lemma contraction_meas {f : Wave} (h : ContinuousOn f (Iio 0))
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) : AEStronglyMeasurable (contraction f) μ := by
  let S := (Iio (0:ℝ)) ×ˢ (Iio (0:ℝ))
  have c : ContinuousOn (contraction f) S :=
    (h.comp continuousOn_fst (fun _ (ht : _ ∈ S) => ht.1)).mul
      (h.comp continuousOn_snd (fun _ (ht : _ ∈ S) => ht.2)).star
  rw [← Measure.restrict_eq_self_of_ae_mem (s := S) hμ]
  exact c.aestronglyMeasurable (measurableSet_Iio.prod measurableSet_Iio)

private lemma pointwise (hm : m ≠ 0) (x y : ℝ) (hx : x < 0) (hy : y < 0) :
    Tendsto (fun k => contraction (mode k m) (x,y) - contraction (approxMode k m) (x,y))
      (𝓝[>] 0) (𝓝 0) := by
  have lim (x : ℝ) (hp : x < 0) :
      Tendsto (fun k : ℝ => mode k m x-approxMode k m x) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun k : ℝ => -k*x) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).neg.mul_const x)
      · filter_upwards [self_mem_nhdsWithin] with k hk using
          mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hp
    simpa only [mode,approxMode,leading,mul_zero,mul_sub,Function.comp_def] using
      ((late_expansion m).comp e).const_mul (Bulk.power (3/2) x)
  obtain ⟨C,_,hC⟩ := global_bound hm
  have a : (fun k => conj (mode k m y)) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound (‖Bulk.power (3/2) y‖*C)
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [RCLike.norm_conj,mode,norm_mul,norm_one,mul_one]
    exact mul_le_mul_of_nonneg_left (hC _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy)).1
      (norm_nonneg _)
  have b : (fun k => approxMode k m x) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound (‖Bulk.power (3/2) x‖*C)
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [approxMode,norm_mul,norm_one,mul_one]
    exact mul_le_mul_of_nonneg_left (hC _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx)).2
      (norm_nonneg _)
  have e := (lim x hx).zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp a)
  have j := (lim y hy).star
  rw [star_zero] at j
  have l := e.add (j.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp b))
  rw [add_zero] at l
  apply l.congr'
  exact .of_forall fun _ => by simp only [star_def,map_sub,contraction];ring


/-- The infinite-window version needs only absolute integrability after
the two common powers of time are included. A fixed Abel factor can be
part of w. No uniform estimate in the Abel parameter is used. -/
theorem halfline_error (hm : m ≠ 0)
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (momentWeight w) μ)
    {u du : ℝ → Wave} (hf : ∀ k : ℝ, 0 < k → InIn.Free k (Δ m) (u k) (du k))
    (hp : ∀ k : ℝ, 0 < k → Tendsto (fun x : ℝ => u k x/x * exp (ix k*x))
      atBot (𝓝 (Bulk.incomingNorm k))) :
    Tendsto (fun k => pairIntegral μ w (u k) - pairIntegral μ w (approxMode k m))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hC⟩ := global_bound hm
  let bound (t : ℝ × ℝ) := momentWeight w t*(C*C)
  have j : Integrable bound μ := hi.mul_const _
  let F (k : ℝ) (t : ℝ × ℝ) := w t * contraction (u k) t
  let G (k : ℝ) (t : ℝ × ℝ) := w t * contraction (approxMode k m) t
  have both (k : ℝ) (hk : 0 < k) :
      (Integrable (F k) μ ∧ Integrable (G k) μ) ∧
      ∀ᵐ t ∂μ, ‖F k t-G k t‖ ≤ bound t + bound t := by
    have e := (mode_eq hk hm (hf k hk) (hp k hk)).1
    have z : ∀ᵐ t ∂μ, ‖F k t‖ ≤ bound t ∧ ‖G k t‖ ≤ bound t := by
      filter_upwards [hμ] with t ht
      have a := hC _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht.1)
      have b := hC _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht.2)
      simp only [F,G,contraction,e ht.1,e ht.2,mode,approxMode,norm_mul,RCLike.norm_conj,
        bound,momentWeight]
      have p (x y : ℝ) (h : 0 ≤ y) (hx : x ≤ C) (hy : y ≤ C) :
          ‖w t‖*(‖Bulk.power (3/2) t.1‖*x*(‖Bulk.power (3/2) t.2‖*y)) ≤
          momentWeight w t*(C*C) := by
        have l := mul_le_mul_of_nonneg_left (mul_le_mul hx hy h hc)
          (by unfold momentWeight;positivity : 0 ≤ momentWeight w t)
        unfold momentWeight at l ⊢
        exact (le_of_eq (by ring)).trans l
      exact ⟨p _ _ (norm_nonneg _) a.1 b.1,p _ _ (norm_nonneg _) a.2 b.2⟩
    have c : ContinuousOn (u k) (Iio 0) :=
      fun _ ht => ((hf k hk).d _ ht).continuousAt.continuousWithinAt
    exact ⟨⟨j.mono' (hw.mul (contraction_meas c hμ)) (z.mono fun _ ht => ht.1),
      j.mono' (hw.mul (contraction_meas (approx_cont m hk) hμ)) (z.mono fun _ ht => ht.2)⟩,
      z.mono fun _ ht => (norm_sub_le _ _).trans (add_le_add ht.1 ht.2)⟩
  have e := tendsto_integral_filter_of_dominated_convergence
    (F := fun k t => F k t-G k t) (l := 𝓝[>] (0:ℝ)) (μ := μ) (f := fun _ => (0:ℂ))
    (fun t => bound t + bound t)
    ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).mono fun k hk =>
      ((both k hk).1.1.sub (both k hk).1.2).aestronglyMeasurable)
    ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).mono fun k hk => (both k hk).2) (j.add j)
    (hμ.mono fun t ht => by
      have z := (pointwise hm _ _ ht.1 ht.2).const_mul (w t)
      rw [mul_zero] at z
      apply z.congr'
      filter_upwards [self_mem_nhdsWithin] with k hk
      have b := (mode_eq hk hm (hf k hk) (hp k hk)).1
      simp only [mul_sub,F,G,contraction,b ht.1,b ht.2])
  rw [integral_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [integral_sub (both k hk).1.1 (both k hk).1.2]
  rfl

end Clock.BD.Schlafli
