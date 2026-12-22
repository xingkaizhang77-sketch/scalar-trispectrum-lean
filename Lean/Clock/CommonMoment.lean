module
public import Clock.Resonance
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

private lemma phase_limit {f : ℝ → ℂ} {z : ℂ} (h : Tendsto f atTop (𝓝 z)) (hz : z ≠ 0) :
    Tendsto (fun n => unitPhase (f n)) atTop (𝓝 (unitPhase z)) :=
  h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm)
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma hyper_phase {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℝ => unitPhase (Complex.cosh (InIn.angle (n*x)))) atTop
      (𝓝 (turn (-(Real.pi/4)))) ∧
    Tendsto (fun n : ℝ => unitPhase (Complex.sinh (InIn.angle (n*x)))) atTop
      (𝓝 (turn (-(Real.pi/4)))) := by
  let a := -(Real.pi/4)
  have e : Tendsto (fun n : ℝ => (decay (n*x):ℂ) * turn (-a)) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp
      (decay_zero.comp (tendsto_id.atTop_mul_const hx))).mul_const (turn (-a))
  have f (y : ℝ) :
      ↑(2*Real.exp (-(Real.pi*y/2))) * Complex.cosh (InIn.angle y) =
        turn a + decay y * turn (-a) ∧
      ↑(2*Real.exp (-(Real.pi*y/2))) * Complex.sinh (InIn.angle y) =
        turn a - decay y * turn (-a) := by
    have h₁ : (Real.exp (-(Real.pi*y/2)):ℂ) * Complex.exp (InIn.angle y) = turn a := by
      rw [ofReal_exp,← Complex.exp_add,turn]
      congr 1
      unfold InIn.angle a ix
      push_cast
      ring
    have h₂ : (Real.exp (-(Real.pi*y/2)):ℂ) * Complex.exp (-InIn.angle y) = decay y * turn (-a) := by
      rw [ofReal_exp,← Complex.exp_add,decay,turn,ofReal_exp,← Complex.exp_add]
      congr 1
      unfold InIn.angle a ix
      push_cast
      ring
    rw [Complex.cosh,Complex.sinh,ofReal_mul,ofReal_ofNat,← h₁,← h₂]
    constructor <;> ring
  have p (n : ℝ) : 0 < 2*Real.exp (-(Real.pi*(n*x)/2)) := by positivity
  have k : unitPhase (turn a) = turn a := by rw [unitPhase,turn_norm,ofReal_one,div_one]
  constructor
  · have g := phase_limit (e.const_add (turn a)) (by simpa using turn_ne a)
    rw [add_zero,k] at g
    apply g.congr'
    filter_upwards with n
    rw [← (f (n*x)).1,phase_scale (p n)]
  · have g := phase_limit (e.const_sub (turn a)) (by simpa using turn_ne a)
    rw [sub_zero,k] at g
    apply g.congr'
    filter_upwards with n
    rw [← (f (n*x)).2,phase_scale (p n)]

lemma linear_limit (x : ℝ) (b : ℂ) :
    Tendsto (fun n : ℝ => (ix (n*x)+b)/(n:ℂ)) atTop (𝓝 (ix x)) := by
  have e := ((Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul b |>.const_add (ix x)
  simp only [ofReal_zero,mul_zero,add_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [ix,Function.comp_apply,ofReal_inv,ofReal_mul]
  field_simp [ofReal_ne_zero.mpr hn.ne']

private lemma delta_phase {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℝ => unitPhase (Δ (n*x))) atTop (𝓝 I) := by
  have e := phase_limit (linear_limit x (3/2)) (by simp [ix,hx.ne'])
  rw [show unitPhase (ix x) = I by rw [ix,phase_scale hx]; simp [unitPhase]] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [unitPhase_div,phase_real hn,div_one,Δ,add_comm]

/-- The common moment before the kinematic polynomials and the signed weights. -/
def joint (l m : ℝ) := g l m (-m) * 2 * Complex.sinh (InIn.angle (l-m)) *
    Gamma (1/2+ix (l-m)) * I

lemma joint_phase (l m : ℝ) :
    unitPhase (joint l m) =
    unitPhase (gammaPart l m) * unitPhase (Complex.cosh (InIn.angle (l+m))) *
      unitPhase (Complex.sinh (InIn.angle (l-m))) / (unitPhase (Δ (l+m))*unitPhase (Δ (l-m))) := by
  have e : joint l m =
      gammaPart l m * Complex.cosh (InIn.angle (l+m)) * Complex.sinh (InIn.angle (l-m)) /
      (Δ (l+m)*Δ (l-m)) * (2/(T*S)) *
      (Gamma (1/2-ix (l-m))*Gamma (1/2+ix (l-m))) := by
    unfold joint gammaPart g R R.Γden
    rw [sub_neg_eq_add,show -ix (-m) = ix m by simp [ix]]
    simp only [div_eq_mul_inv,mul_inv]
    ring_nf
    rw [I_sq]
    ring
  have h : unitPhase (Gamma (1/2-ix (l-m))*Gamma (1/2+ix (l-m))) = 1 := by
    rw [show 1/2-ix (l-m) = conj (1/2+ix (l-m)) by simp [ix,map_ofNat];ring,
      Gamma_conj,mul_comm,mul_conj,half_norm]
    exact phase_real (div_pos Real.pi_pos (Real.cosh_pos _))
  rw [e,unitPhase_mul,h,mul_one,unitPhase_mul,
    show unitPhase (2/(T*S)) = 1 by
      simpa [T,S] using phase_real (by positivity : 0 < 2/(Real.sqrt 2 * Real.sqrt Real.pi)),mul_one,
    unitPhase_div,unitPhase_mul,unitPhase_mul,unitPhase_mul]

lemma joint_phase_limit {l m : ℝ} (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => unitPhase (joint (n*l) (n*m)) / turn (δ (n*l) (n*m))) atTop
      (𝓝 1) := by
  have hp := add_pos (hm.trans hl) hm
  have hd := sub_pos.mpr hl
  have e := (((gamma_part_limit hm hl).mul (hyper_phase hp).1).mul
    (hyper_phase hd).2).div ((delta_phase hp).mul (delta_phase hd)) (by simp)
  rw [mul_assoc (-I),← turn_add,show -(Real.pi/4) + -(Real.pi/4) = -(Real.pi/2) by ring,
      show turn (-(Real.pi/2)) = -I by simp [turn,ix,Complex.exp_neg,Complex.exp_pi_div_two_mul_I],
      neg_mul_neg,div_self (by simp)] at e
  apply e.congr'
  filter_upwards with n
  simp only [Pi.div_apply,joint_phase,mul_add,mul_sub]
  ring

lemma joint_complex {l m : ℝ} (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => (n:ℂ)^2 * joint (n*l) (n*m) / turn (δ (n*l) (n*m))) atTop
      (𝓝 (↑(Real.pi * Real.sqrt (l/m) / (l^2-m^2)):ℂ)) := by
  have h (x y : ℝ) : normSq (joint x y) = normSq (g x y (-y)) * (2*Real.pi) := by
    simp only [joint,normSq_mul,normSq_I,normSq_ofNat,(hyper _).2,half_norm,ch]
    field_simp [(Real.cosh_pos _).ne']
  have hl' := hm.trans hl
  have hp := add_pos hl' hm
  have hd := sub_pos.mpr hl
  have hq : 0 < l^2-m^2 := by rw [sq_sub_sq];positivity
  have root : Real.sqrt (G l m * (2*Real.pi)) = Real.pi * Real.sqrt (l/m) / (l^2-m^2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by unfold G; positivity) (by positivity)]
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),sq_sub_sq]
    unfold G
    field_simp
  have g₁ := ((g_limit l m hm hl).mul_const (2*Real.pi)).sqrt
  rw [root] at g₁
  have e := ((Complex.continuous_ofReal.tendsto _).comp g₁).mul (joint_phase_limit hm hl)
  rw [mul_one] at e
  apply e.congr'
  filter_upwards with n
  rw [Function.comp_apply,mul_assoc,← h,normSq_eq_norm_sq,
    show n^4=(n^2)^2 by ring,← mul_pow,Real.sqrt_sq (by positivity : 0 ≤ n^2 * ‖joint (n*l) (n*m)‖),
    ofReal_mul,ofReal_pow,unitPhase]
  by_cases hz : joint (n*l) (n*m) = 0
  · simp [hz]
  field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
end Clock.BD
