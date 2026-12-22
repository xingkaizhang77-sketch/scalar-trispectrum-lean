module
public import Clock.ManuscriptWave
public import Clock.Phase

/-! Homogeneity of the three complete leading signals read from the
manuscript. The comparison uses the signed amplitudes, including their
zeros, and the phase at the scaled masses. -/
@[expose] public noncomputable section
namespace Clock.Paper

private lemma scaled_vertex (c l m n : ℝ) (hn : 0 < n) :
    2 * (1-c) * (n*l)^2 / (n*m*(n*l+n*m)) = 2 * (1-c) * l^2 / (m*(l+m)) := by
  rw [show n*m*(n*l+n*m) = n^2*(m*(l+m)) by ring,show
    2 * (1-c) * (n*l)^2 = n^2 * (2*(1-c)*l^2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hn.ne')]

lemma match_collapsed (α Λ c l m n K L prodK : ℝ) (hn : 0 < n) (_hm : 0 < m) (_hl : m < l) :
    TeX.collapsedWave α Λ c (n*l) (n*m) K L prodK =
    (Real.pi*α^2/(128*m*Λ^4)*(K*L)^(3/2:ℝ)/prodK^3) / n *
      (amplitude (1-c) l m ^ 2 * Real.cos ((n*l-n*m)*Real.log (L/K))) := by
  rw [TeX.collapsedWave,scaled_vertex c l m n hn,amplitude,sub_sub_cancel]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private lemma scaled_shape (l m n r t u : ℝ) :
    tri (fun x => x*(1-2*x)/(n*l+n*m-2*(n*l)*x)) r t u = shape l m r t u / n := by
  have e (x : ℝ) : n*l+n*m-2*(n*l)*x = den l m x*n := by unfold den; ring
  simp only [tri,shape,e,div_mul_eq_div_div,add_div]

lemma match_single (α Λ c l m n k₁ k₂ k₃ k₄ r t u : ℝ)
    (hn : 0 < n) (_hm : 0 < m) (_hl : m < l) :
    TeX.singleWave α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ r t u =
    (α^2/(4*Λ^4*k₁^2*k₂^2*k₃^2*k₄^3)) / n *
      (((k₁+k₂+k₃)/k₄)^(-(3/2:ℝ)) *
        ((Real.pi * Real.sqrt (l/m) / (l+m) * total (1-c) l m (shape l m r t u)) *
          Real.cos ((n*l-n*m)*Real.log ((k₁+k₂+k₃)/k₄) - δ (n*l) (n*m)))) := by
  have e : 2*(1-c)*(n*l)*(n*l-n*m)/(n*l+n*m) =
      n*(2*(1-c)*l*(l-m)/(l+m)) := by
    rw [← mul_add,← mul_sub,show 2*(1-c)*(n*l)*(n*(l-m)) = n*(n*(2*(1-c)*l*(l-m))) by ring,
      mul_div_mul_left _ _ hn.ne',mul_div_assoc]
  have f : (1-c)*(n*l)^2/(n*m)^2 = (1-c)*l^2/m^2 := by
    rw [mul_pow,mul_pow,mul_left_comm,mul_div_mul_left _ _ (pow_ne_zero 2 hn.ne')]
  have g : (1-c)*(n*l)/(n*m) = (1-c)*l/m := by
    rw [mul_left_comm,mul_div_mul_left _ _ hn.ne']
  have h (a b z : ℝ) : n*a*b*(z/n) = a*b*z := by field_simp
  rw [TeX.singleWave,scaled_vertex c l m n hn,e,f,g,mul_div_mul_left _ _ hn.ne',
    scaled_shape l m n r t u, ← mul_add n, h]
  rw [total,sub_sub_cancel,TeX.phaseShift,δ]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma match_squeezed (α Λ c l m n k₁ k₂ k₃ : ℝ) (hn : 0 < n) (_hm : 0 < m) (_hl : m < l) :
    TeX.squeezedWave α Λ c (n*l) (n*m) k₁ k₂ k₃ =
    (α^2*(k₁+k₂)^3/(2*Λ^3*(k₁*k₂*k₃)^3)) / n^2 *
      (((k₁+k₂)/k₃)^(-(3/2:ℝ)) *
        ((Real.pi * Real.sqrt (l/m) / (l^2-m^2) / 4 * (c * amplitude (1-c) l m)) *
          Real.cos ((n*l-n*m)*Real.log ((k₁+k₂)/k₃) - δ (n*l) (n*m)))) := by
  rw [TeX.squeezedWave,scaled_vertex c l m n hn,mul_div_mul_left _ _ hn.ne',
    show (n*l)^2-(n*m)^2 = n^2*(l^2-m^2) by ring,amplitude,sub_sub_cancel,
    TeX.phaseShift,δ]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end Clock.Paper
