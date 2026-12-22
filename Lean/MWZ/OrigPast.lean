module
public import MWZ.OrigFuture
import all Clock.InitialDiagonal

/-! Abel estimate for the cubic surface at the EARLY endpoint of the
outer interval. Adapted from Clock.OuterCutPast with the actual test
function −U' S G/η² in place of the Klein–Gordon flux. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Past
open InIn Initial
variable {r m s : ℝ} {u du : Wave} {R e : ℝ}

def pulse (m r s : ℝ) (u : Wave) (T : ℝ) :=
  (T:ℂ)^Δ m * exp (I*r*s*T) * H u T

theorem pulse_cont (r s : ℝ) (hu : Free r (Δ m) u du) :
    ContinuousOn (pulse m r s u) (Ioi 0) := by
  have a : ContinuousOn (fun T : ℝ => (T:ℂ)^Δ m) (Ioi 0) :=
    continuous_ofReal.continuousOn.cpow_const (fun _ hx => Or.inl (mem_Ioi.mp hx))
  have v : ContinuousOn u (Iio 0) := fun x hx => (hu.d x hx).continuousAt.continuousWithinAt
  have b : ContinuousOn (H u) (Ioi 0) :=
    (v.comp continuous_neg.continuousOn (fun _ hx => neg_lt_zero.mpr hx)).div
      (continuous_ofReal.comp continuous_neg).continuousOn
      (fun _ hx => ofReal_ne_zero.mpr (neg_lt_zero.mpr hx).ne)
  exact (a.mul (show Continuous (fun T : ℝ => exp (I*r*s*T)) by fun_prop).continuousOn).mul b

theorem resolve_pulse (m e T : ℝ) (u du : Wave) :
    weightAt e T * pulse m r s u T =
      tail m e (freqAt r s s r) (demod r s u du) T +
      tail m e (freqAt r s (-s) r) (demod r (-s) u du) T := by
  have p (d : ℝ) : Initial.tail m e (freqAt r s d r) (demod r d u du) T =
      weightAt e T * (T:ℂ)^Δ m * (exp (I*r*s*T)*D r d u du T) := by
    rw [Initial.tail,mul_assoc,undo]
  rw [p,p,pulse]
  simp only [D,ofReal_neg]
  ring

def initial (K : Kernel r (Δ m)) (A B : ℂ) (T : ℝ) :=
  surface (external r (-1) (by norm_num))
    (combined (Δ m) (fun y => K.v y*A) (fun y => K.dv y*A)) (-T) -
  surface (external r 1 (by norm_num))
    (combined (Δ m) (fun y => K.u y*B) (fun y => K.du y*B)) (-T)

lemma initial_eq (K : Kernel r (Δ m)) (A B : ℂ) {T : ℝ} (hT : 0 < T) :
    initial K A B T =
      -(r:ℂ)^2*extNorm r*A*pulse m r (-1) K.v T -
      -(r:ℂ)^2*extNorm r*B*pulse m r 1 K.u T := by
  have n := ofReal_ne_zero.mpr hT.ne'
  simp only [initial, surface, external, light, plane, combined, power, Pi.mul_apply,
    pulse,H,ofReal_neg,ofReal_one,neg_neg]
  field_simp

private theorem single_tail (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) :
    (∀ e : ℝ, 0 < e → IntegrableOn
        (fun T => weightAt e T * pulse m r s u T) (Ioi 1)) ∧
      Tendsto (fun e => ∫ T in Ioi (1:ℝ), weightAt e T * pulse m r s u T) (𝓝[>] 0) (𝓝 0) := by
  have f (d : ℝ) (hd : d^2=1) := FastFamily.of_bound (r := r) (a := r)
    (demod_bound bd) (demod_rate hu bd hr hd) (demod_regular hu hr hd)
  have g := SlowFamily.of_bound (r := r) (a := r)
    (reverse_decay hu bd hr hs) (demod_regular hu hr hs).continuousOn
  obtain ⟨_,_,h₁⟩ := f s hs
  obtain ⟨_,hk,h₂⟩ := f (-s) ((neg_sq s).trans hs)
  obtain ⟨_,hj,h₃⟩ := g
  obtain ⟨A,hA⟩ := slow_bound m hj
  obtain ⟨B,hB⟩ := fast_bound m hr hk
  have h : r ∈ Icc r r := ⟨le_rfl,le_rfl⟩
  simp_rw [resolve_pulse (r := r) (s := s) m _ _ u du]
  constructor
  · exact fun e he => ((h₁ r h).integrable m _ he).add ((h₂ r h).integrable m _ he)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have k : Tendsto (fun e : ℝ => (A+B)*Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (A+B)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with ε he hε
  rw [integral_add ((h₁ r h).integrable m _ he) ((h₂ r h).integrable m _ he),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA _ _ _ he (le_of_lt hε) (h₃ r h))
    (hB _ _ _ he (le_of_lt hε) (freq_bound hr hs le_rfl) (h₂ r h)))

private theorem single_int (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) (hR : 0 < R) (he : 0 < e) :
    IntegrableOn (fun T => weightAt e T * pulse m r s u T) (Ioi R) := by
  have i := (single_tail hu bd hr hs).1 e he
  rcases le_total 1 R with h|h
  · exact i.mono_set (Ioi_subset_Ioi h)
  rw [← Ioc_union_Ioi_eq_Ioi h]
  have c := ((show Continuous (weightAt e) by unfold weightAt; fun_prop).continuousOn.mul
    (pulse_cont r s hu)).mono (show Icc R 1 ⊆ Ioi 0 from fun _ hx => hR.trans_le hx.1)
  exact (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union i

private theorem single_zero (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) (hR : 0 < R) :
    Tendsto (fun e => ∫ T in Ioi R, weightAt e T * pulse m r s u T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨i,t⟩ := single_tail hu bd hr hs
  have c : uIcc R 1 ⊆ Ioi 0 := fun _ h => (lt_min hR one_pos).trans_le h.1
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((continuous_ofReal.continuousOn.mul (pulse_cont r s hu)).mono c)
  have v : Tendsto (fun e => ∫ T in R..1, weightAt e T * pulse m r s u T) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have k : Tendsto (fun e : ℝ => e^2*K*|1-R|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).pow 2).mul_const K).mul_const |1-R|
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
    filter_upwards [self_mem_nhdsWithin] with ε he
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro T hT
    have a : 0 < T := c (uIoc_subset_uIcc hT)
    have b := hK T (uIoc_subset_uIcc hT)
    rw [weightAt,show (ε:ℂ)^2*T*exp (-↑ε*T)*pulse m r s u T =
      ((ε:ℂ)^2*exp (-↑ε*T))*(↑T*pulse m r s u T) by ring,norm_mul,norm_mul,norm_pow,
      norm_real,Real.norm_eq_abs,sq_abs,norm_exp,neg_mul,neg_re,← ofReal_mul,ofReal_re]
    exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp he).le a.le))))
      b (norm_nonneg _) (sq_nonneg _)
  have e := v.add t
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact intervalIntegral.integral_interval_add_Ioi (single_int hu bd hr hs hR he) (i _ he)

private lemma split (H : Vacuum r m) (A B : ℂ) (hR : 0 < R) (e : ℝ) :
    (fun T => weightAt e T * initial H.kernel A B T) =ᵐ[volume.restrict (Ioi R)]
      fun T => (-(r:ℂ)^2*extNorm r*A)*(weightAt e T * pulse m r (-1) H.v T) -
        (-(r:ℂ)^2*extNorm r*B)*(weightAt e T * pulse m r 1 H.u T) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [initial_eq H.kernel A B (hR.trans ht)]
  simp only [Vacuum.kernel]
  ring

theorem initial_int (H : Vacuum r m) (A B : ℂ) (hR : 0 < R) (he : 0 < e) :
    IntegrableOn (fun T => weightAt e T * initial H.kernel A B T) (Ioi R) := by
  have a := (single_int H.negative H.negData H.pos (by norm_num) hR he).const_mul (-(r:ℂ)^2*extNorm r*A)
  have b := (single_int H.free H.posData H.pos (by norm_num) hR he).const_mul (-(r:ℂ)^2*extNorm r*B)
  exact (a.sub b).congr (split H A B hR e).symm

theorem initial_zero (H : Vacuum r m) (A B : ℂ) (hR : 0 < R) :
    Tendsto (fun e => ∫ T in Ioi R, weightAt e T * initial H.kernel A B T) (𝓝[>] 0) (𝓝 0) := by
  have a := (single_zero H.negative H.negData H.pos (by norm_num) hR).const_mul (-(r:ℂ)^2*extNorm r*A)
  have b := (single_zero H.free H.posData H.pos (by norm_num) hR).const_mul (-(r:ℂ)^2*extNorm r*B)
  have h := a.sub b
  rw [mul_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [integral_congr_ae (split H A B hR ε),
    integral_sub ((single_int H.negative H.negData H.pos (by norm_num) hR he).const_mul (-(r:ℂ)^2*extNorm r*A))
      ((single_int H.free H.posData H.pos (by norm_num) hR he).const_mul (-(r:ℂ)^2*extNorm r*B)),
    integral_const_mul,integral_const_mul]

end MWZ.Original.Bridge.Past

