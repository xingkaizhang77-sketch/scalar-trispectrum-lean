module
public import Clock.InitialLimit
public import Clock.Reading
/-! Uniform removal of a finite past cutoff, including the moving future
endpoint. The short interval contributes only order ε² to the Abel mean. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def growth (K T : ℝ) := K*(1+T^3)

private lemma growth_integrable {e : ℝ} (he : 0 < e) (K : ℝ) :
    IntegrableOn (fun t => ‖weightAt e t‖ * growth K t) (Ioi (0:ℝ)) := by
  have i (j : ℕ) : IntegrableOn (fun t => t^j * Real.exp (-e*t)) (Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < (j:ℝ) by linarith [show (0:ℝ) ≤ ↑j by positivity]) one_pos he
  apply (((i 1).add (i 4)).const_mul (e^2*K)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [weightAt,growth,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,
    abs_of_pos (mem_Ioi.mp ht),norm_exp,neg_mul,neg_re,← ofReal_mul,ofReal_re,Pi.add_apply]
  ring

private lemma growth_limit {e : ℝ} (he : 0 < e) (K : ℝ) :
    Tendsto (fun t => ‖damping e t‖ * growth K t) atTop (𝓝 0) := by
  have i (j : ℕ) : Tendsto (fun t => t^j * Real.exp (-e*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j e he
  have h := (((i 0).add ((i 1).const_mul e)).add ((i 3).add ((i 4).const_mul e))).const_mul K
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have v : ‖1+(e:ℂ)*t‖=1+e*t := by
    rw [← ofReal_mul, ← ofReal_one, ← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [damping,norm_mul,v]
  simp only [growth,norm_exp,neg_mul,neg_re,← ofReal_mul,ofReal_re]
  ring

structure SurfaceBounds (S : Set ℝ) (f : ℝ → ℝ → Wave) : Prop where
  cont : ∀ x b, b ≤ 0 → ContinuousOn (fun t => f x t b) (Ioi 0)
  growth_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, ∀ t b, 0 < t → b ≤ 0 → ‖f x t b‖ ≤ growth K t
  limit : ∀ t : ℝ, 0 < t → Tendsto (fun p : ℝ × ℝ => f p.2 t 0 - f p.2 t (-p.1))
    ((𝓝[>] 0) ×ˢ 𝓟 S) (𝓝 0)

variable {S : Set ℝ} {f : ℝ → ℝ → Wave} (h : SurfaceBounds S f)

def meanAt (f : ℝ → ℝ → Wave) (e x : ℝ) :=
  ∫ t in Ioi (0:ℝ), weightAt e t * f x t 0

def trunc (f : ℝ → ℝ → Wave) (e : ℝ) (p : ℝ × ℝ) :=
  (Ioc p.1 p.1⁻¹).indicator (fun t => weightAt e t * f p.2 t (-p.1))

private lemma wt (e : ℝ) : Continuous (weightAt e) := by unfold weightAt; fun_prop

include h in
private lemma integrable_full {e : ℝ} (he : 0 < e) {x : ℝ} (hx : x ∈ S)
    {b : ℝ} (hb : b ≤ 0) :
    IntegrableOn (fun t => weightAt e t * f x t b) (Ioi (0:ℝ)) := by
  obtain ⟨K,_,H⟩ := h.growth_bound
  apply (growth_integrable he K).mono'
    (((wt e).continuousOn.mul (h.cont x b hb)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (H x hx t b ht hb) (norm_nonneg _)

include h in
private lemma mean_converges {e : ℝ} (he : 0 < e) :
    TendstoUniformlyOn (fun a x => InIn.average e a (fun t => f x t (-a))) (meanAt f e) (𝓝[>] 0) S := by
  let F := (𝓝[>] (0:ℝ)) ×ˢ 𝓟 S
  have ha : Tendsto Prod.fst F (𝓝[>] (0:ℝ)) := tendsto_fst
  have hS : ∀ᶠ p in F, p.2 ∈ S := tendsto_snd.eventually (show ∀ᶠ x in 𝓟 S, x ∈ S by simp)
  have ho : ∀ᶠ p in F, 0 < p.1 := ha.eventually self_mem_nhdsWithin
  obtain ⟨K,hK,H⟩ := h.growth_bound
  let diff := fun (p : ℝ × ℝ) t => weightAt e t * f p.2 t 0 - trunc f e p t
  have int : Tendsto (fun p => ∫ t in Ioi (0:ℝ), diff p t) F (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict (Ioi (0:ℝ))) (G := ℂ)]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖weightAt e t‖ * growth K t + ‖weightAt e t‖ * growth K t)
    · filter_upwards [ho,hS] with p hp hx
      exact ((integrable_full h he hx le_rfl).sub
        ((integrable_full h he hx (neg_nonpos.mpr hp.le)).indicator measurableSet_Ioc)).aestronglyMeasurable
    · filter_upwards [ho,hS] with p hp hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have k (b : ℝ) (hb : b ≤ 0) : ‖weightAt e t * f p.2 t b‖ ≤ ‖weightAt e t‖ * growth K t := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (H _ hx t b ht hb) (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (k _ le_rfl)
        ((norm_indicator_le_norm_self _ _).trans (k _ (neg_nonpos.mpr hp.le))))
    · exact (growth_integrable he K).add (growth_integrable he K)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have lim := (h.limit t ht).const_mul (weightAt e t)
      rw [mul_zero] at lim
      apply lim.congr'
      filter_upwards [ha.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mem_Ioi.mp ht))),
        (tendsto_inv_nhdsGT_zero.comp ha).eventually (eventually_ge_atTop t)] with p h₁ h₂
      unfold diff trunc
      rw [indicator_of_mem (show t ∈ Ioc p.1 p.1⁻¹ from ⟨h₁,h₂⟩),mul_sub]
  have tip : Tendsto (fun p : ℝ × ℝ => damping e p.1⁻¹ * f p.2 p.1⁻¹ (-p.1)) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      ((growth_limit he K).comp (tendsto_inv_nhdsGT_zero.comp ha))
    filter_upwards [ho,hS] with p hp hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (H _ hx _ _ (inv_pos.mpr hp) (neg_nonpos.mpr hp.le)) (norm_nonneg _)
  rw [tendstoUniformlyOn_iff_tendsto,tendsto_uniformity_iff_dist_tendsto_zero]
  have final := (int.sub tip).norm
  rw [sub_zero,norm_zero] at final
  apply final.congr'
  filter_upwards [ho,hS,ha.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))]
    with p hp hx hs
  have le : p.1 ≤ p.1⁻¹ := le_trans (le_of_lt hs) (one_le_inv₀ hp |>.mpr (le_of_lt hs))
  unfold diff trunc meanAt InIn.average
  rw [integral_sub (integrable_full h he hx le_rfl)
    ((integrable_full h he hx (neg_nonpos.mpr hp.le)).indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc p.1 p.1⁻¹ ⊆ Ioi 0 from fun _ ht => hp.trans ht.1),
    dist_eq_norm_sub,intervalIntegral.integral_of_le le]
  congr 1
  abel

include h in
private lemma short_converges : TendstoUniformlyOn (fun e x => meanAt f e x -
    ∫ T in Ioi (1:ℝ), weightAt e T * f x T 0) (fun _ => 0) (𝓝[>] 0) S := by
  obtain ⟨K,hK,H⟩ := h.growth_bound
  have c : Tendsto (fun e : ℝ => e^2*(K*2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).pow 2).mul_const (K*2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,c.eventually (gt_mem_nhds hε)] with e he hδ
  intro x hx
  have ep := mem_Ioi.mp he
  have i := integrable_full h ep hx le_rfl
  rw [dist_zero_left,meanAt,← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (Ioi_subset_Ioi zero_le_one)),
    add_sub_cancel_right,← intervalIntegral.integral_of_le zero_le_one]
  apply lt_of_le_of_lt _ (show e^2*(K*2)<ε from hδ)
  have hh (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖weightAt e t*f x t 0‖ ≤ e^2*(K*2) := by
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨hp,hs⟩ := ht
    have hw : ‖weightAt e t‖ ≤ e^2 := by
      simp only [weightAt,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,abs_of_pos hp,
        norm_exp,neg_mul,neg_re,← ofReal_mul,ofReal_re]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
          (mul_le_of_le_one_right (sq_nonneg _) hs)
    have h₁ := H x hx t 0 hp le_rfl
    have h₂ : growth K t ≤ K*2 := by
      unfold growth
      exact mul_le_mul_of_nonneg_left (by linarith [show t^3 ≤ 1 from pow_le_one₀ hp.le hs]) hK
    rw [norm_mul]
    exact mul_le_mul hw (h₁.trans h₂) (norm_nonneg _) (sq_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem SurfaceBounds.means {S : Set ℝ} {f : ℝ → ℝ → Wave} (h' : SurfaceBounds S f) :
    ∃ J : ℝ → Wave, (∀ e : ℝ, 0 < e →
      TendstoUniformlyOn (fun a x => InIn.average e a (fun t => f x t (-a))) (J e)
        (𝓝[>] 0) S) ∧
      TendstoUniformlyOn (fun e x => J e x - ∫ T in Ioi (1:ℝ), weightAt e T * f x T 0)
        (fun _ => 0) (𝓝[>] 0) S :=
  ⟨meanAt f,fun _ he => mean_converges h' he,short_converges h'⟩
end Clock.Bulk.SK.Initial
