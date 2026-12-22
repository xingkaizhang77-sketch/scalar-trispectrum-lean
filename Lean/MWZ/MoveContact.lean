module
public import MWZ.MoveFlux
import all Clock.Reading
/-! Evaluate one physical contact on the real line with its finite part
inside the common-endpoint average. The missing weight at the lower
integration limit is quadratic and cannot affect the finite answer. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moving
open Clock.InIn MWZ.Window MWZ.Window.Split

lemma missing (e w : ℝ) (he : 0 < e) :
    Tendsto (fun a : ℝ => (damping e a - 1) * ((a:ℂ)^s w/s w)) (𝓝[>] 0) (𝓝 0) := by
  have f : Tendsto (fun a : ℝ => e^2 * a^((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [← Real.sqrt_eq_rpow]
    simpa using ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (e^2)
  simp_rw [← mul_div_assoc]
  suffices H : Tendsto (fun a : ℝ => (damping e a - 1) * (a:ℂ)^s w) (𝓝[>] 0) (𝓝 0) by
    simpa using H.div_const (s w)
  apply squeeze_zero_norm' _ f
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  have i := (show Continuous (weightAt e) by unfold weightAt;fun_prop).intervalIntegrable 0 a (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := damping e) (f' := fun t => -weightAt e t)
    (fun t _ => damping_deriv e t) i.neg
  rw [show damping e 0 = 1 by simp [damping]] at h
  have b : ‖damping e a-1‖ ≤ e^2 * a^2 := by
    rw [← h]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e^2*a) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le ha.le] at ht
      have ht0 := ht.1
      rw [norm_neg,weightAt,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
        sq_abs,norm_real,Real.norm_eq_abs,abs_of_pos ht0,norm_exp,neg_mul,
        neg_re,← ofReal_mul,ofReal_re]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
    · rw [sub_zero,abs_of_pos ha]; ring
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos ha]
  apply (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg ha.le _)).trans_eq
  rw [mul_assoc,← Real.rpow_two a,← Real.rpow_add ha]
  norm_num [s,ix]

def monoFP (w : ℝ) (z : ℂ) (c : Cutoffs) :=
  fp w leg z (-c.b) (-c.a)

lemma read_mono (w : ℝ) (z : ℂ) (hz : z.re=0) (hi : z.im ≠ 0) :
    Reads (monoFP w z) (value w (1/4) 0 z) := by
  let g := InIn.vertex w leg z
  have cg : ContinuousOn g (Ioi 0) :=
    (Mcont _ _).mul (show Continuous (fun x : ℝ => leg (z*x)) by unfold leg;fun_prop).continuousOn
  let F := fun c : Cutoffs => ∫ x in -c.b..-c.a, g x
  have i := primitive_regular F g (fun _ => rfl) cg
  have eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
      sampleAt (monoFP w z) a t = (∫ x in a..t, g x) + (a:ℂ)^s w / s w := by
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩]
    simp only [monoFP,fp,neg_neg,g]
  constructor
  · intro e a he ha hs
    have u := i e a he ha hs
    have v := (show Continuous (weightAt e) by unfold weightAt;fun_prop).intervalIntegrable a a⁻¹ (μ := volume)
    apply (u.add (v.mul_const ((a:ℂ)^s w / s w))).congr
    intro t ht
    have j := pos ha hs (uIoc_subset_uIcc ht)
    simp only [sampleAt,dite_eq_left (show 0 < a ∧ 0 < t from ⟨ha,j⟩),F,neg_neg,mul_add,monoFP,fp,g]
  obtain ⟨L,l,h⟩ := dressed_eval w leg (1/4) 0 z hz hi (by intro;unfold leg;ring)
  refine ⟨L,?_,h⟩
  intro e he
  have v := (l e he).add (missing e w he)
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with a ha hs
  let J := (a:ℂ)^s w / s w
  have k := (show Continuous (weightAt e) by unfold weightAt;fun_prop).intervalIntegrable a a⁻¹ (μ := volume)
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := damping e) (f' := fun t => -weightAt e t)
    (fun t _ => damping_deriv e t) k.neg
  rw [intervalIntegral.integral_neg] at b
  have c : IntervalIntegrable (fun t => weightAt e t * (∫ x in a..t, g x)) volume a a⁻¹ := by
    apply (i e a he ha hs).congr
    intro t ht
    dsimp only
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs (uIoc_subset_uIcc ht)⟩]
    simp only [F,neg_neg]
  rw [observation,average_ext e a ha hs (G := fun t => (∫ x in a..t, g x) + J) (fun _ ht => eq ha ht)]
  unfold dressed
  rw [← average_integral _ _ _ ha hs cg]
  simp only [InIn.average,mul_add,intervalIntegral.integral_add c (k.mul_const J),
    intervalIntegral.integral_mul_const,J]
  linear_combination (a:ℂ)^s w / s w * b

end MWZ.Moving
