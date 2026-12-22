module
public import MWZ.ExchangeCarrierE

/-! An endpoint correction tending to zero at the past boundary has
zero Abel value. The proof scales the endpoint by the real switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open Clock.Bulk.SK Clock.Bulk.SK.Initial
open MWZ.Spectrum (pos0)

lemma kernel_bound {M : ℝ} :
    IntegrableOn (fun t => ‖weightAt 1 t‖ * M) (Ioi (0:ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => t * Real.exp (-1*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ) < 1 by norm_num) one_pos (show (0:ℝ)<1 by norm_num)
  apply (h.mul_const M).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [weightAt,norm_exp,abs_of_pos (mem_Ioi.mp ht)]

def pastSample (F : Wave) (e : ℝ) :=
  (Ioi e).indicator (fun x => weightAt 1 x * F (e⁻¹*x))

lemma past_scale (F : Wave) {e : ℝ} (he : 0<e) :
    (∫ x in Ioi (0:ℝ), pastSample F e x) =
    (∫ t in Ioi (1:ℝ), weightAt e t * F t) := by
  rw [pastSample,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi he.le)]
  rw [show Ioi e = Ioi (e*1) by rw [mul_one],
    ← integral_comp_mul_left_Ioi' _ _ he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [inv_mul_cancel_left₀ he.ne',real_smul]
  simp only [weightAt,ofReal_one,ofReal_mul,neg_mul,one_mul]
  ring

lemma past_zero {F : Wave} (h : ContinuousOn F (Ioi 0)) (d : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun e => ∫ T in Ioi (1:ℝ), weightAt e T * F T) pos0 (𝓝 0) := by
  obtain ⟨R,m⟩ := eventually_atTop.1 (d.norm.eventually
    (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)))
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.mono (show Icc 1 R ⊆ Ioi (0:ℝ) from fun _ ht => zero_lt_one.trans_le ht.1))
  have g : Tendsto (fun e => ∫ t in Ioi (0:ℝ), pastSample F e t) pos0 (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖weightAt 1 t‖ * max 1 C)
    · filter_upwards [self_mem_nhdsWithin] with e he
      have a := mem_Ioi.mp he
      apply AEStronglyMeasurable.indicator _ measurableSet_Ioi
      exact ((show Continuous (weightAt 1) by unfold weightAt;fun_prop).continuousOn.mul
        (h.comp (continuous_const.mul continuous_id).continuousOn
          (show MapsTo (fun x => e⁻¹*x) (Ioi 0) (Ioi 0) from fun _ ht =>
            mul_pos (inv_pos.mpr a) ht))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      by_cases l : e<x
      · rw [pastSample,indicator_of_mem (mem_Ioi.mpr l),norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rcases le_total R (e⁻¹*x) with a|a
        · exact (m _ a).le.trans (le_max_left _ _)
        exact (b _ ⟨(le_inv_mul_iff₀ (mem_Ioi.mp he)).2 (by simpa using l.le),a⟩).trans
          (le_max_right _ _)
      simp only [pastSample,indicator_of_notMem (show x ∉ Ioi e from l),norm_zero]
      positivity
    · exact kernel_bound
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have j := (d.comp (tendsto_inv_nhdsGT_zero.atTop_mul_const (mem_Ioi.mp hx))).const_mul (weightAt 1 x)
    rw [mul_zero] at j
    apply j.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mem_Ioi.mp hx))] with e he
    rw [pastSample,indicator_of_mem (mem_Ioi.mpr he)];rfl
  rw [integral_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with e he using past_scale F he

lemma zero_of_surface {f : ℝ → Wave} {A : Cutoffs → ℂ}
    (b : SurfaceBounds univ (fun _ => f)) (hz : Tendsto (fun t => f t 0) atTop (𝓝 0))
    (eq : ∀ c : Cutoffs, c.a ≤ c.b → -1 < c.b → A c = f (-c.a) c.b) : Reads A 0 := by
  have val {a t : ℝ} (ha : 0<a) (hs : a<1) (h : a≤t) : sampleAt A a t = f t (-a) := by
    rw [sampleAt,dite_eq_left ⟨ha,ha.trans_le h⟩,eq _ (neg_le_neg h) (neg_lt_neg hs)]
    simp
  constructor
  · intro e a _ ha hs
    have c := (b.cont 0 (-a) (neg_nonpos.mpr ha.le)).mono
      (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => pos ha hs ht)
    have L : a ≤ a⁻¹ := hs.le.trans ((one_le_inv₀ ha).mpr hs.le)
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      (c.congr fun t ht => val ha hs (by rw [uIcc_of_le L] at ht;exact ht.1))).intervalIntegrable
  obtain ⟨J,hj,g⟩ := b.means
  refine ⟨fun e => J e 0,?_,?_⟩
  · intro e he
    apply ((hj e he).tendsto_at (mem_univ 0)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha hs
    have L : a ≤ a⁻¹ := le_trans (le_of_lt hs) ((one_le_inv₀ ha).mpr (le_of_lt hs))
    rw [observation,InIn.average,InIn.average,val ha hs L]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le L] at ht
    simp only [val ha hs ht.1]
  have j := (g.tendsto_at (mem_univ 0)).add (past_zero (b.cont 0 0 le_rfl) hz)
  simpa only [zero_add,sub_add_cancel] using j

end MWZ.ExchangeSurface
