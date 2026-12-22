module
public import MWZ.BDMass
/-! Work with the cutoff averaging operator of Clock.ContactAverage,
including its upper boundary at 1/a. No undamped limit exchange. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window.Late

def ExpTail (f : ℝ → ℝ) : Prop := ∀ e : ℝ, 0 < e →
  Tendsto (fun t => f t * Real.exp (-e*t)) atTop (𝓝 0)
variable {f g : ℝ → ℝ}
lemma ExpTail.var : ExpTail (fun t => t) := by
  intro e he
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 e he
lemma ExpTail.const (c : ℝ) : ExpTail (fun _ => c) := by
  intro e he
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 e he).const_mul c
lemma ExpTail.add (h : ExpTail f) (k : ExpTail g) : ExpTail (fun t => f t+g t) := by
  intro e he
  simpa only [add_mul,add_zero] using (h e he).add (k e he)
lemma ExpTail.mul (h : ExpTail f) (k : ExpTail g) : ExpTail (fun t => f t*g t) := by
  intro e he
  have a : 0 < e/2 := by positivity
  have z := (h _ a).mul (k _ a)
  rw [zero_mul] at z
  apply z.congr
  intro t
  rw [mul_mul_mul_comm,← Real.exp_add,show -(e/2)*t + -(e/2)*t = -e*t by ring]

variable {p : Model} (R : Profile p)
lemma Profile.exponential (d D : ℝ) : ExpTail (R.poly d D) := by
  have leg : ExpTail (legCost d D R.a R.b) := by
    unfold legCost
    repeat' first | exact ExpTail.const _ | exact ExpTail.var | apply ExpTail.add | apply ExpTail.mul
  have a : ExpTail (R.leftCost d D) := by
    unfold Profile.leftCost costA
    repeat' first | exact leg | exact ExpTail.const _ | exact ExpTail.var | apply ExpTail.add | apply ExpTail.mul
  have b : ExpTail (R.arm d D) := by
    unfold Profile.arm costM
    dsimp only
    repeat' first | exact leg | exact ExpTail.const _ | exact ExpTail.var | apply ExpTail.add | apply ExpTail.mul
  unfold Profile.poly
  dsimp only
  repeat' first | exact a | exact b | exact ExpTail.const _ | exact ExpTail.var | apply ExpTail.add | apply ExpTail.mul

variable {s e d D : ℝ} {F : Cutoffs → ℂ}

lemma sample_limit (a : Wave) (u : ∀ t, ∀ l : 0 < t, Tendsto (throughCut l F) future (𝓝 (a t)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => sampleAt F x t) (𝓝[>] (0:ℝ)) (𝓝 (a t)) := by
  have n : Tendsto (fun x : ℝ => -x) (𝓝[>] (0:ℝ)) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).neg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
  refine ((u _ ht).comp n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [sampleAt, throughCut, mem_Ioi.mp hx, ht, cut]

def Profile.fee (d D e : ℝ) := ∫ t in Ioi (0:ℝ), e^2*(R.poly d D t * Real.exp (-e*t))

theorem Profile.averaged (he : 0 < e) (hf : EndsAt F)
    (h : ∀ t, ∀ l : 0 < t, EstimateAll l s (R.poly d D t/t) F) :
    ∃ z, Tendsto (observation F e) (𝓝[>] (0:ℝ)) (𝓝 z) ∧ ‖z‖ ≤ R.fee d D e * s^2 := by
  obtain ⟨m,f,_,v⟩ := hf
  have u (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
      ‖sampleAt F a t‖ ≤ R.poly d D t/t * s^2 := by
    rw [sampleAt, dite_eq_left ⟨ha,ht⟩]
    exact (h _ ht).uniform _ (neg_lt_zero.mpr ha)
  let B (t : ℝ) := e^2*(R.poly d D t * Real.exp (-e*t))*s^2
  have major (t : ℝ) (ht : 0 < t) (z : ℂ) (hz : ‖z‖ ≤ R.poly d D t/t*s^2) :
      ‖weightAt e t * z‖ ≤ B t := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq
    simp only [weightAt,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg he.le,
      Real.norm_of_nonneg ht.le,norm_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    unfold B
    field_simp
  have dom (t : ℝ) (ht : 0 < t) : ‖weightAt e t * f t‖ ≤ B t := by
    obtain ⟨z,hz,hz'⟩ := (h _ ht).exists_limit
    rw [tendsto_nhds_unique (v _ ht) hz]
    exact major t ht z hz'
  have hi : IntegrableOn B (Ioi 0) := (((R.grows d D).finite he).const_mul (e^2)).mul_const _
  refine ⟨∫ t in Ioi (0:ℝ), weightAt e t * f t, ?_, ?_⟩
  case refine_2 =>
    rw [fee, ← integral_mul_const]
    exact norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem measurableSet_Ioi dom)
  let W (a : ℝ) := (Ioc a a⁻¹).indicator (fun t => weightAt e t * sampleAt F a t)
  have pos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have i : Tendsto (fun a => ∫ t in Ioi (0:ℝ), W a t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0:ℝ), weightAt e t * f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi ?_
    · filter_upwards [pos] with a ha
      have mw : Measurable (weightAt e) := by unfold weightAt; fun_prop
      exact ((mw.mul (m a ha)).indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [pos] with a ha
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro t ht
      by_cases j : t ∈ Ioc a a⁻¹
      · rw [show W a t = _ from indicator_of_mem j _]
        exact major t ht _ (u a t ha ht)
      · simp only [W,indicator_of_notMem j,norm_zero]
        exact (norm_nonneg _).trans (dom t ht)
    · apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro t ht
      refine ((sample_limit f v ht).const_mul (weightAt e t)).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mem_Ioi.mp ht)),
        tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop t)] with a ha ha'
      simp only [W, indicator_of_mem (show t ∈ Ioc a a⁻¹ from ⟨ha,ha'⟩)]
  have tail : Tendsto (fun a => damping e a⁻¹ * sampleAt F a a⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have pol := ((((ExpTail.const 1).add ((ExpTail.const e).mul ExpTail.var)).mul
      (R.exponential d D)) e he).mul_const (s^2)
    rw [zero_mul] at pol
    refine squeeze_zero_norm' ?_ (pol.comp tendsto_inv_nhdsGT_zero)
    filter_upwards [pos, tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (1:ℝ))] with a ha h1
    let t := a⁻¹
    have ht : 0 < t := inv_pos.mpr ha
    have uc := u a t ha ht
    have uc' : ‖sampleAt F a t‖ ≤ R.poly d D t * s^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht] at uc
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans uc
    have um : ‖damping e t‖ ≤ Real.exp (-e*t) * (1+e*t) := by
      rw [damping,norm_mul,norm_exp]
      simp only [neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa [norm_mul,Real.norm_of_nonneg he.le,Real.norm_of_nonneg ht.le] using
        norm_add_le (1:ℂ) ((e:ℂ)*t)
    rw [norm_mul]
    apply (mul_le_mul um uc' (norm_nonneg _) ((norm_nonneg _).trans um)).trans_eq
    simp only [Function.comp_apply,t]
    ring
  have small : ∀ᶠ a in 𝓝[>] (0:ℝ), a < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  rw [← zero_add (∫ t in Ioi (0:ℝ), weightAt e t * f t)]
  refine (tail.add i).congr' ?_
  filter_upwards [pos,small] with a ha h1
  have sub : Ioc a a⁻¹ ⊆ Ioi 0 := fun _ ht => lt_trans ha ht.1
  unfold W observation Clock.InIn.average
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset sub,
    intervalIntegral.integral_of_le (h1.le.trans ((one_le_inv₀ ha).mpr h1.le))]
end MWZ.Window.Late
