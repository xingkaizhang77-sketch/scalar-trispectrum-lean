module
public import Clock.AppendixB
public import Clock.SumFrequency

/-! Compare both oscillations of Appendix B with the leading
external-soft result. The comparison is additive, including at a
zero of the leading shape. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper.AppendixB
open InIn

variable {α Λ c l m r t u k₁ k₂ k₃ k₄ : ℝ}

/-- Factor out the difference-frequency phase from the exact pair. -/
def coherent (c l m r t u P : ℝ) :=
  coef c l m m r t u + BD.turn (-(2*m*Real.log P)) * coef c l m (-m) r t u

lemma wave_pair (c l m r t u P : ℝ) :
    AppendixC.oscillatory P (l-m) (coef c l m m r t u) +
    AppendixC.oscillatory P (l+m) (coef c l m (-m) r t u) =
    P^(-(3/2:ℝ)) * (coherent c l m r t u P * exp (-ix ((l-m)*Real.log P))).re := by
  have e : phasePower P l m * BD.turn (-(2*m*Real.log P)) = phasePower P l (-m) := by
    rw [phasePower,phasePower,BD.turn,mul_assoc,← exp_add]
    congr 2
    unfold ix
    push_cast
    ring
  have w : phasePower P l m * coherent c l m r t u P =
      phasePower P l m * coef c l m m r t u + phasePower P l (-m) * coef c l m (-m) r t u := by
    rw [coherent,mul_add,← mul_assoc _ (BD.turn _),e]
  have a := congrArg Complex.re w
  rw [add_re,AppendixC.wave_re _ _ _ (coef _ _ _ _ _ _ _),AppendixC.wave_re _ _ (-m),sub_neg_eq_add,phasePower,
    mul_assoc,mul_comm _ (coherent _ _ _ _ _ _ _),mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at a
  exact a.symm

/-- The complex limit holds for any scan of the phase. -/
theorem coherent_of_plus (ha : α ≠ 0) (hl : m < l) (hm : 0 < m)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (h : Tendsto (fun n : ℝ => (n:ℂ) * coef c (n*l) (n*m) (-(n*m)) r t u) atTop (𝓝 0))
    (p : ℝ → ℝ) :
    Tendsto (fun n : ℝ => (n:ℂ) * coherent c (n*l) (n*m) r t u (p n) /
      BD.turn (δ (n*l) (n*m))) atTop
      (𝓝 (↑(Real.pi * Real.sqrt (l/m) / (l+m) * total (1-c) l m (shape l m r t u)):ℂ)) := by
  obtain ⟨_,resp,G,_⟩ := physical_coefficients α c l m ha hm hl r t u hr ht hu hs ar at' au
  have z : Tendsto (fun n : ℝ => BD.turn (-(2*(n*m)*Real.log (p n))) *
      ((n:ℂ) * coef c (n*l) (n*m) (-(n*m)) r t u) /
      BD.turn (δ (n*l) (n*m))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_div,BD.turn_norm,div_one,norm_mul (BD.turn _),one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp h
  have v := (sum_complex ha hm hl hs ar at' au G resp).add z
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : graphSum α c l m r t u n = coef c (n*l) (n*m) (n*m) r t u := graphSum_eq ha G hn
  rw [e,coherent]
  ring

theorem leading_of_plus (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1)
    (h : Tendsto (fun n : ℝ => (n:ℂ) * coef c (n*l) (n*m) (-(n*m))
      (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃))) atTop (𝓝 0)) :
    let K := k₁+k₂+k₃
    Tracks 1 (fun n => kernels α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄)
      (fun n => TeX.singleWave α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ (k₁/K) (k₂/K) (k₃/K)) := by
  intro K
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  refine ⟨fun n => signal α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄,
    fun n hn => finite ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃ h₄ ar at' au,?_⟩
  have v := coherent_of_plus ha hl hm hr ht hu hs ar at' au h (fun _ => K/k₄)
  have b := (rotate_error v (fun n => (n*l-n*m)*Real.log (K/k₄))).const_mul
    (α^2/(4*Λ^4*k₁^2*k₂^2*k₃^2*k₄^3) * (K/k₄)^(-(3/2:ℝ)))
  rw [mul_zero] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_assoc (n:ℂ),mul_re (n:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero,
    match_single _ _ _ _ _ _ _ _ _ _ _ _ _ hn hm hl,pow_one]
  simp only [signal,wave_pair,K]
  field_simp

/-- Both projected frequencies and all four diagrams give the
leading single-soft waveform after the finite-mass regulator limits. -/
theorem leading (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    let K := k₁+k₂+k₃
    Tracks 1 (fun n => kernels α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄)
      (fun n => TeX.singleWave α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ (k₁/K) (k₂/K) (k₃/K)) := by
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  exact leading_of_plus ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au (plus_zero hm hl hr ht hu hs ar at' au)

end Clock.Paper.AppendixB
