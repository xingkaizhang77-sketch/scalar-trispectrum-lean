module
public import Clock.Mellin

open Complex Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Clock
lemma half_norm (x : ℝ) :
    normSq (Gamma (1/2 + ix x)) = Real.pi / Real.cosh (Real.pi*x) := by
  apply ofReal_injective
  rw [← mul_conj, ← Gamma_conj, show conj (1/2+ix x) = 1-(1/2+ix x) by
    simp [map_ofNat, ix]; ring, Gamma_mul_Gamma_one_sub,
    show (Real.pi:ℂ)*(1/2+ix x) = Real.pi/2 - (-(Real.pi:ℂ)*x)*I by unfold ix; ring,
    Complex.sin_pi_div_two_sub, Complex.cos_mul_I, neg_mul, Complex.cosh_neg,
    ofReal_div, ofReal_cosh, ofReal_mul]

lemma modulus (w : ℝ) :
    normSq (J w) = Real.pi/(16*Real.cosh (Real.pi*w))*((w^2+25/4)/(w^2+9/4)) := by
  have a : normSq (ix w+5/2) = w^2+25/4 := by
    norm_num [normSq_apply,ix]
    ring
  have b : normSq (ix w-3/2) = w^2+9/4 := by
    norm_num [normSq_apply,ix]
    ring
  unfold J
  rw [normSq_mul, normSq_mul, normSq_div,a,b,half_norm]
  norm_num
  ring

def cross (l m : ℝ) := (2:ℂ)^(-2*ix m) * (Gamma (-ix m)/Gamma (ix m)) *
    J (l+m) * conj (J (l-m))

lemma cross_norm (l m : ℝ) (hm : 0 < m) :
    normSq (cross l m) = normSq (J (l-m))*normSq (J (l+m)) := by
  have hg : Gamma (ix m) ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have := congrArg im he
    simp [ix,hm.ne'] at this
  have hp : normSq ((2:ℂ)^(-2*ix m)) = 1 := by
    rw [normSq_eq_norm_sq, ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2)]
    simp [ix]
  have hc : -ix m = conj (ix m) := by simp [ix]
  unfold cross
  rw [normSq_mul,normSq_mul,normSq_mul,hp,normSq_div,hc,Gamma_conj,normSq_conj,
    normSq_conj,div_self (mt normSq_eq_zero.mp hg)]
  ring

def decay (w : ℝ) := Real.exp (-(Real.pi*w))
def scaled (w : ℝ) := Real.exp (Real.pi*w)*normSq (J w)
lemma unscale (w : ℝ) : normSq (J w) = decay w * scaled w := by
  unfold scaled decay
  rw [← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

lemma decay_zero : Tendsto decay atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)

lemma scaled_limit : Tendsto scaled atTop (𝓝 (Real.pi/8)) := by
  have hf : Tendsto (fun w : ℝ => w^2+9/4) atTop atTop :=
    tendsto_atTop_mono (fun w => show w^2 ≤ w^2+9/4 by linarith)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h := (((hf.const_div_atTop 4).const_add 1).div
    ((decay_zero.pow 2).const_add 1) (by norm_num)).const_mul (Real.pi/8)
  norm_num at h
  apply h.congr'
  filter_upwards with w
  simp only [scaled,modulus,Real.cosh_eq,decay,Real.exp_neg]
  have hp := Real.exp_pos (Real.pi*w)
  have hq : 0 < w^2+9/4 := by positivity
  field_simp
  ring

/-- Forward orientation at |log R|. E is the sum of the opposite-branch
weights. q² is the same-branch Boltzmann weight. -/
def cis (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩
def forward (E q a b x y θ : ℝ) (Z : ℂ) :=
  E*(a*cis x+b*cis y+cis θ*(Z+conj Z)) +
  I*(a*cis x+q^2*b*cis y+cis θ*(Z+q^2*conj Z)) -
  I*(q^2*a*cis x+b*cis y+cis θ*(q^2*Z+conj Z))

def summed (E q a b x y θ : ℝ) (Z : ℂ) :=
  2*a*(E*Real.cos x-(1-q^2)*Real.sin x) +
  2*b*(E*Real.cos y+(1-q^2)*Real.sin y) +
  4*Real.cos θ*(E*Z.re-(1-q^2)*Z.im)

lemma branches (E q a b x y θ : ℝ) (Z : ℂ) :
    2*(forward E q a b x y θ Z).re = summed E q a b x y θ Z := by
  simp [forward,summed,cis,pow_two]
  ring

def E (l m : ℝ) := Real.exp (Real.pi*(l-m)) + decay (l+m)
def ratio (w : ℝ) := (w^2+25/4)/(w^2+9/4)
def envelope (l m : ℝ) := (E l m ^ 2 + (1-decay m ^ 2)^2) * normSq (cross l m)

lemma scaling (w : ℝ) :
    (1+decay w^2)*scaled w = Real.pi/8*ratio w := by
  simp only [scaled,modulus,Real.cosh_eq,decay,Real.exp_neg,ratio]
  have hp := Real.exp_pos (Real.pi*w)
  field_simp
  ring

/-- Exact factorization of the c=1 SK envelopes, before taking limits.
The nonlocal identity holds on either side of threshold. -/
lemma weights (l m : ℝ) (hm : 0 < m) :
    E l m*normSq (J (l-m)) = (1+decay l^2)*scaled (l-m) ∧
    E l m*normSq (J (l+m)) = decay m^2*(1+decay l^2)*scaled (l+m) ∧
    envelope l m = decay m^2*(Real.pi/8)^2*ratio (l-m)*ratio (l+m) := by
  have hv : decay (l+m) = decay (l-m)*decay m^2 := by
    unfold decay
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have he : E l m * decay (l-m) = 1+decay l^2 := by
    unfold E decay
    rw [add_mul,← Real.exp_add,← Real.exp_add,pow_two,← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
    congr 2
    ring
  refine ⟨?_,?_,?_⟩
  · rw [unscale,← mul_assoc,he]
  · rw [unscale,hv,← he]
    ring
  · have h : (E l m^2+(1-decay m^2)^2)*decay (l-m)*decay (l+m) =
        decay m^2*(1+decay (l-m)^2)*(1+decay (l+m)^2) := by
      rw [hv,show E l m = (decay (l-m))⁻¹ + decay (l-m)*decay m^2 by
        rw [E,hv]; simp [decay,Real.exp_neg]]
      have hn : 0 < decay (l-m) := Real.exp_pos _
      field_simp
      ring
    unfold envelope
    rw [cross_norm _ _ hm,unscale,unscale (l+m)]
    calc
      _ = decay m^2*((1+decay (l-m)^2)*scaled (l-m))*((1+decay (l+m)^2)*scaled (l+m)) :=
        by linear_combination scaled (l-m)*scaled (l+m)*h
      _ = _ := by rw [scaling,scaling]; ring

lemma ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have hf : Tendsto (fun w : ℝ => w^2+9/4) atTop atTop :=
    tendsto_atTop_mono (fun w => show w^2 ≤ w^2+9/4 by linarith)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h := hf.const_div_atTop 4
  have e := h.const_add 1
  rw [add_zero] at e
  apply e.congr'
  filter_upwards with w
  unfold ratio
  have : 0 < w^2+9/4 := by positivity
  field_simp
  ring
end Clock
