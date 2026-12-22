module
public import MWZ.CutPast
import all Clock.ShortSurface
import all Clock.InitialAlgebra
/-! Moving the lower limit of a convolution with the external vertex.
At equal hard magnitudes the coefficient of the incoming frequency
has a zero of order one in 1/T. This permits a bounded modulation with
logarithmic derivative bounded in norm, even when that modulation has
no ordinary limit as T goes to infinity. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open Clock.InIn Clock.Bulk.SK.Initial

structure Modulation (f : ℝ → Wave) : Prop where
  continuous : ∀ b, b ≤ 0 → ContinuousOn (fun t => f t b) (Ioi 0)
  uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ t b, 0 < t → b ≤ 0 → ‖f t b‖ ≤ M
  limit : ∀ t, 0 < t → Tendsto (f t) future (𝓝 (f t 0))
  smooth : ContDiffOn ℝ 1 (fun t => f t 0) (Ioi 0)
  rate : deriv (fun t => f t 0) =O[atTop] fun t : ℝ => t⁻¹

variable {r m s : ℝ} {u du : Wave} {f : ℝ → Wave}

lemma Modulation.divT (h : Modulation f) :
    FastFamily r r (fun _ t => f t 0 * (t:ℂ)⁻¹) := by
  let g := fun t => f t 0
  have hc : ContDiffOn ℝ 1 g (Ioi 0) := h.smooth
  have n (t : ℝ) (ht : t ∈ Ioi 0) := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  obtain ⟨M,_,b⟩ := h.uniform
  have gO : g =O[atTop] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound M
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa using b t 0 ht le_rfl
  have i : (fun t : ℝ => (t:ℂ)⁻¹) =O[atTop] fun t : ℝ => t⁻¹ := by
    apply IsBigO.of_bound 1
    exact .of_forall fun _ => by simp
  have j := i.trans ((tendsto_inv_atTop_zero (𝕜 := ℝ)).isBigO_one ℝ)
  apply FastFamily.of_bound
  · simpa only [mul_one] using gO.mul j
  · have z := (h.rate.mul i).sub (gO.mul (i.mul i) |>.trans (by simp only [one_mul];exact isBigO_refl _ _))
    simp only [← sq,inv_pow] at z
    apply z.congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hg := (hc.differentiableOn_one t ht).differentiableAt (Ioi_mem_nhds ht)
    erw [(hg.hasDerivAt.mul ((dreal t).inv (n t ht))).deriv]
    simp [g]
    ring
  · exact hc.mul ((show ContDiffOn ℝ 1 (fun t : ℝ => (t:ℂ)) (Ioi 0) by exact Complex.ofRealCLM.contDiff.contDiffOn).inv n)

lemma fast_modulated (h : Modulation f) (hs : s^2=1) :
    FastFamily r r (fun _ t => Initial.shape r m s (-s) r t * f t 0) := by
  have a := h.divT (r := r)
  have b := FastFamily.inv (a := r) (r := r)
  have c (z : ℂ) := FastFamily.const (a := r) (r := r) (fun _ => z) continuous_const
  have k := ((c (-Δ m*I*s*r)).mul a).add (((c (Δ m-1)).mul a).mul b)
  convert k using 1
  ext x T : 2
  have e : (s:ℂ)^2 = 1 := by exact_mod_cast hs
  simp only [Initial.shape,ofReal_neg,div_eq_mul_inv,← inv_pow]
  ring_nf
  simp only [I_sq,e]
  ring

lemma moving_zero (h : Modulation f) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) :
    Tendsto (fun e => ∫ T in Ioi (1:ℝ),
      weightAt e T * (Initial.single m r s u du T * f T 0)) (𝓝[>] 0) (𝓝 0) := by
  let g := fun d T => Initial.shape r m s d r T * demod r d u du T * f T 0
  have ig (d : ℝ) (hd : d^2=1) : ContinuousOn (g d) (Ioi 0) := by
    have j : ContinuousOn (fun t : ℝ => Initial.shape r m s d r t) (Ioi 0) := by
      have n (x : ℝ) (hx : x ∈ Ioi 0) : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
      unfold Initial.shape
      fun_prop (disch := aesop)
    exact (j.mul (demod_regular hu hr hd).continuousOn).mul (h.continuous 0 le_rfl)
  obtain ⟨K,k,F⟩ := (fast_modulated (m := m) (r := r) h hs).mul
    (FastFamily.of_bound (demod_bound bd) (demod_rate hu bd hr ((neg_sq s).trans hs))
      (demod_regular hu hr ((neg_sq s).trans hs)))
  have W : Fast K (g (-s)) := by
    simpa only [g,mul_right_comm _ (f _ 0)] using F r ⟨le_rfl,le_rfl⟩
  obtain ⟨L,l,G⟩ := (shape_fast (r := r) (a := r) m s s).slow_mul
    (SlowFamily.of_bound (reverse_decay hu bd hr hs) (demod_regular hu hr hs).continuousOn)
  obtain ⟨M,j,B⟩ := h.uniform
  have Y : Slow (L*M) (g s) := by
    intro t ht
    rw [mul_comm L, mul_div_assoc, mul_comm M]
    exact (norm_mul_le _ _).trans (mul_le_mul (G r ⟨le_rfl,le_rfl⟩ t ht)
      (B t 0 (zero_lt_one.trans_le ht) le_rfl) (norm_nonneg _) (by positivity))
  obtain ⟨A,hA⟩ := slow_bound m (mul_nonneg l j)
  obtain ⟨B',hB⟩ := fast_bound m hr k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have b : Tendsto (fun e : ℝ => (A+B')*Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (A+B')
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with e he v
  have a (T : ℝ) : weightAt e T * (Initial.single m r s u du T * f T 0) =
      Initial.tail m e (freqAt r s s r) (g s) T + Initial.tail m e (freqAt r s (-s) r) (g (-s)) T := by
    rw [← mul_assoc,resolve_single m r e T u du hr hs]
    simp only [Initial.tail,g,add_mul,mul_assoc]
  simp_rw [a]
  rw [integral_add (Y.integrable m _ he ((ig s hs).mono (Ici_subset_Ioi.mpr one_pos))) (W.integrable m _ he),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA e _ _ he (le_of_lt v) Y)
    (hB e _ _ he (le_of_lt v) (freq_bound hr hs le_rfl) W))
end MWZ.Moving

namespace MWZ.Moving
open Clock.InIn Clock.Bulk.SK.Initial
variable {r m s : ℝ} {u du : Wave} {f : ℝ → Wave}

def sample (m r s : ℝ) (u du : Wave) (f : ℝ → Wave) (w : Cutoffs) :=
  Initial.single m r s u du (-w.a) * f (-w.a) w.b

theorem read_moving (h : Modulation f) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) (hm : m ≠ 0) :
    Reads (sample m r s u du f) 0 := by
  let F := fun (_ : ℝ) T b => Initial.single m r s u du T * f T b
  have cont (x b : ℝ) (hb : b ≤ 0) : ContinuousOn (fun t => F x t b) (Ioi 0) :=
    (single_cont r s hu).mul (h.continuous b hb)
  have eq (t a : ℝ) (ha : 0 < a) (ht : 0 < t) :
      sampleAt (sample m r s u du f) a t = F r t (-a) := by
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩]
    simp only [sample,neg_neg,F]
  have Y : SurfaceBounds {r} F := by
    obtain ⟨K,k,uK⟩ := single_growth r 0 hm hu bd hr (by rw [← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one])
    obtain ⟨M,j,B⟩ := h.uniform
    refine ⟨cont,⟨K*M,mul_nonneg k j,?_⟩,?_⟩
    · intro _ _ t b ht hb
      apply (norm_mul_le _ _).trans
      have e := mul_le_mul (uK r ⟨le_rfl,by simp⟩ t ht) (B t b ht hb)
        (norm_nonneg _) (show 0 ≤ Initial.growth K t by unfold Initial.growth; positivity)
      exact e.trans_eq (by unfold Initial.growth;ring)
    · intro t ht
      have l : Tendsto (fun z : ℝ × ℝ => -z.1)
          ((𝓝[>] 0) ×ˢ 𝓟 ({r} : Set ℝ)) future := by
        have g : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 ({r} : Set ℝ)) (𝓝[>] 0) := tendsto_fst
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa using (g.mono_right nhdsWithin_le_nhds).neg
        filter_upwards [g.eventually self_mem_nhdsWithin] with z hz
        exact neg_lt_zero.mpr hz
      have a := (((h.limit t ht).comp l).const_mul (Initial.single m r s u du t)).const_sub
        (Initial.single m r s u du t * f t 0)
      rw [sub_self] at a
      exact a
  constructor
  · intro e a _ ha h1
    have c := (cont r (-a) (neg_nonpos.mpr ha.le)).mono
      (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => Clock.InIn.pos ha h1 ht)
    have d : EqOn (sampleAt (sample m r s u du f) a) (fun t => F r t (-a)) (uIcc a a⁻¹) :=
      fun t ht => eq t a ha (Clock.InIn.pos ha h1 ht)
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      (c.congr d)).intervalIntegrable
  obtain ⟨J,j,v⟩ := Y.means
  refine ⟨fun e => J e r,?_,?_⟩
  · intro e he
    apply ((j e he).tendsto_at (mem_singleton r)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha h1
    exact (average_ext e a ha h1 (fun t ht => eq t a ha ht)).symm
  · have z := (v.tendsto_at (mem_singleton r)).add (moving_zero h hu bd hr hs)
    simpa only [F,sub_add_cancel,add_zero] using z
end MWZ.Moving
