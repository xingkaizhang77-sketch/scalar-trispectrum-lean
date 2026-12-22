module
public import Clock.AppendixA

/-! The four amplitudes of Appendix A on either side of the threshold.
All limits use the finite-parameter complex coefficients with the full
normalization. A limiting coefficient can vanish by cancellation. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.AppendixA
open InIn

variable {l m y w c b : ℝ}

private lemma decay_mul (x y : ℝ) : decay x * decay y = decay (x+y) := by
  rw [decay,decay,decay,← Real.exp_add]
  congr 1
  ring

private lemma decay_limit (hw : 0 < w) :
    Tendsto (fun n : ℝ => decay (n*w)) atTop (𝓝 0) :=
  decay_zero.comp (tendsto_id.atTop_mul_const hw)

private lemma gain_limit (hl : 0 < l) (hm : 0 < m) (h : l ≠ m) :
    Tendsto (fun n : ℝ => ‖coeff (n*l) (n*m)‖ * decay (n*max (l-m) 0)) atTop (𝓝 1) := by
  have f : Tendsto (fun n : ℝ => 1-decay (n*m)^2) atTop (𝓝 1) := by
    simpa using (BD.damp hm).const_sub 1
  rcases h.lt_or_gt with lt|gt
  · have e := ((decay_limit (sub_pos.mpr lt)).add (decay_limit (add_pos hl hm))).ofReal.add
      (f.ofReal.const_mul I)
    norm_num at e
    have q := e.norm
    rw [norm_I] at q
    apply q.congr
    intro n
    simp only [coeff,E,max_eq_right (sub_nonpos.mpr lt.le),mul_zero,
      show decay 0 = 1 by simp [decay],mul_one,mul_add]
    rw [show Real.exp (Real.pi*(n*l-n*m)) = decay (n*(m-l)) by unfold decay; congr 1;ring]
    push_cast
    rfl
  · have e := ((BD.damp hl).const_add 1).ofReal.add
      ((f.mul (decay_limit (sub_pos.mpr gt))).ofReal.const_mul I)
    norm_num at e
    have q := e.norm
    rw [norm_one] at q
    apply q.congr
    intro n
    have p := Real.exp_pos (-(Real.pi*(n*(l-m))))
    rw [max_eq_left (sub_nonneg.mpr gt.le)]
    conv_rhs =>
      rw [← Real.norm_of_nonneg (show 0 ≤ decay (n*(l-m)) from p.le),← norm_real,← norm_mul]
    have a : E (n*l) (n*m) * decay (n*(l-m)) = 1 + decay (n*l)^2 := by
      rw [E,add_mul,decay_mul,pow_two,decay_mul,show n*l+n*m+n*(l-m) = n*l+n*l by ring,
        mul_sub n l m,decay,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [coeff,add_mul,mul_assoc I,← ofReal_mul,← ofReal_mul,a]
    push_cast
    rfl

private lemma kernel_limit (hw : w ≠ 0) :
    Tendsto (fun n : ℝ => normSq (J (n*w))/decay (n*|w|)) atTop (𝓝 (Real.pi/8)) := by
  apply (scaled_limit.comp (tendsto_id.atTop_mul_const (abs_pos.mpr hw))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : normSq (J (n*w)) = normSq (J (n*|w|)) := by
    rw [← abs_of_pos hn,← abs_mul,modulus,modulus,sq_abs,abs_of_pos hn]
    rcases le_total 0 (n*w) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.cosh_neg]
  rw [e,unscale,mul_div_cancel_left₀ _ (show decay (n*|w|) ≠ 0 from (Real.exp_pos _).ne')]
  rfl

private lemma vertex_limit (hy : y ≠ 0) (hw : y ≠ l) (c : ℝ) :
    Tendsto (fun n : ℝ => vertex c (n*l) (n*y)) atTop
      (𝓝 (V (↑(1-c:ℝ)) (ix l) (ix y))) := by
  have h₁ : ix y ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
  have h₂ : ix y - ix l ≠ 0 := by
    rw [ix,ix,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (ofReal_injective.ne hw)) I_ne_zero
  have hc : ContinuousAt (fun u => V (↑(1-c:ℝ)) (ix l) u) (ix y) := by
    unfold V
    fun_prop (disch := exact mul_ne_zero h₁ h₂)
  apply (hc.tendsto.comp (BD.linear_limit y (3/2))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [vertex_eq,Function.comp_apply,add_comm (ix (n*y)),← show Δ (n*y)=3/2+ix (n*y) from rfl,
    show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  have hn' := ofReal_ne_zero.mpr hn.ne'
  unfold V
  rw [div_sub' hn',← mul_div_mul_comm,div_div_eq_mul_div,mul_pow]
  ring

/-- Common formula for the magnitudes of either local coefficient,
with y denoting the signed index. -/
private def strength (N c l m y : ℝ) :=
  ‖2*N‖ * ‖coeff l m‖ * (normSq (vertex c l y) * normSq (J (l+y)))

private lemma strength_limit (hl : 0 < l) (hm : 0 < m) (h : l ≠ m)
    (hy : y ≠ 0) (hw : y ≠ l) (hp : l+y ≠ 0) (c : ℝ) (N : ℝ → ℝ)
    (hn : Tendsto (fun n => n*N n) atTop (𝓝 (b*(4/Real.pi)))) :
    Tendsto (fun n : ℝ => n * strength (N n) c (n*l) (n*m) (n*y) /
      decay (n*(|l+y| - max (l-m) 0))) atTop
      (𝓝 (‖b‖ * normSq (V (↑(1-c:ℝ)) (ix l) (ix y)))) := by
  have v := continuous_normSq.continuousAt.tendsto.comp (vertex_limit hy hw c)
  have a := ((hn.const_mul 2).norm.mul (gain_limit hl hm h)).mul (v.mul (kernel_limit hp))
  rw [norm_mul,norm_mul b,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (show 0 ≤ 4/Real.pi by positivity),mul_one,
    show 2*(‖b‖*(4/Real.pi)) * (normSq (V (↑(1-c:ℝ)) (ix l) (ix y)) * (Real.pi/8)) =
      ‖b‖ * normSq (V (↑(1-c:ℝ)) (ix l) (ix y)) by field_simp [Real.pi_ne_zero];ring] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n h₀
  rw [strength,show 2*(n*N n) = n*(2*N n) by ring,norm_mul n,Real.norm_of_nonneg h₀.le,
    Function.comp_apply,mul_add,show decay (n*|l+y|) =
      decay (n*max (l-m) 0) * decay (n*(|l+y|-max (l-m) 0)) by
      rw [decay_mul,← mul_add,add_sub_cancel]]
  have u : decay (n*max (l-m) 0) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

private lemma abs_minus (N c l m : ℝ) :
    ‖minus N c l m‖ = strength N c l m (-m) := by
  rw [minus,norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg (normSq_nonneg _),
    normSq_mul,strength,← sub_eq_add_neg]

private lemma abs_plus (N c l m : ℝ) :
    ‖plus N c l m‖ = strength N c l m m := by
  rw [plus,norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg (normSq_nonneg _),
    normSq_mul,norm_conj,strength]

def rateWeight (b c l y : ℝ) := ‖b‖ * normSq (V (↑(1-c:ℝ)) (ix l) (ix y))

/-- Absolute rates, with the common n⁻¹ removed. The two local exponents
are 0 and 2μ for λ > μ, or μ−λ and μ+λ for λ < μ. Each mixed exponent
is μ. The second mixed component is conjugate to the first. -/
theorem rates (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h : l ≠ m) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    let N := fun n : ℝ => prefactor α Λ (n*m) k₁ k₂ k₃ k₄
    let b := Paper.collapsedNorm α Λ m k₁ k₂ k₃ k₄
    let a := max (m-l) 0
    Tendsto (fun n : ℝ => n*‖minus (N n) c (n*l) (n*m)‖ / decay (n*a)) atTop
      (𝓝 (rateWeight b c l (-m))) ∧
    Tendsto (fun n : ℝ => n*‖plus (N n) c (n*l) (n*m)‖ / decay (n*(2*m-a))) atTop
      (𝓝 (rateWeight b c l m)) ∧
    Tendsto (fun n : ℝ => n*‖mixed (N n) c (n*l) (n*m)‖ / decay (n*m)) atTop
      (𝓝 (Real.sqrt (rateWeight b c l (-m) * rateWeight b c l m))) := by
  intro N b a
  have hn := prefactor_limit α Λ m k₁ k₂ k₃ k₄ hΛ hm h₁ h₂ h₃ h₄
  have d := strength_limit hl hm h (neg_ne_zero.mpr hm.ne') (by linarith)
    (by rw [← sub_eq_add_neg];exact sub_ne_zero.mpr h) c N hn
  have u := strength_limit hl hm h hm.ne' h.symm (add_pos hl hm).ne' c N hn
  have e : |l-m| - max (l-m) 0 = a ∧ |l+m| - max (l-m) 0 = 2*m-a := by
    unfold a
    rw [abs_of_pos (add_pos hl hm)]
    rcases h.lt_or_gt with lt|gt
    · rw [abs_of_neg (sub_neg.mpr lt),max_eq_left (sub_nonneg.mpr lt.le),
        max_eq_right (sub_nonpos.mpr lt.le)]
      constructor <;> ring
    · rw [abs_of_pos (sub_pos.mpr gt),max_eq_left (sub_nonneg.mpr gt.le),
        max_eq_right (sub_nonpos.mpr gt.le)]
      constructor <;> ring
  simp only [← sub_eq_add_neg,e.1,mul_neg,← abs_minus] at d
  simp only [e.2,← abs_plus] at u
  refine ⟨d,u,(d.mul u).sqrt.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hp
  rw [← Real.sqrt_sq (show 0 ≤ n*‖mixed (N n) c (n*l) (n*m)‖ / decay (n*m) by
    unfold decay;positivity)]
  congr 1
  rw [div_mul_div_comm,decay_mul,div_pow,mul_pow,pow_two (decay _),decay_mul,
    show n*a+n*(2*m-a) = n*m+n*m by ring,
    (geometric (N n) c (n*l) (n*m) (mul_pos hp hm)).2,Real.sq_sqrt (by positivity)]
  ring

end Clock.AppendixA
