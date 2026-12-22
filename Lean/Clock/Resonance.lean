module
public import Clock.ImaginaryPhase
public import Clock.Amplitudes
public import Clock.Phase
/-! Phase of the common soft insertion times the leading hard moment.
Use Legendre duplication, so only Γ on the imaginary axis needs an asymptotic. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

def turn (x : ℝ) := Complex.exp (ix x)
lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := by simp [turn,ix]
lemma turn_ne (x : ℝ) : turn x ≠ 0 := exp_ne_zero _
lemma turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn,ix,add_mul,Complex.exp_add]
lemma turn_sub (x y : ℝ) : turn (x-y) = turn x / turn y := by
  simp [turn,ix,sub_mul,Complex.exp_sub]
lemma phase_real {x : ℝ} (h : 0 < x) : unitPhase x = 1 := by
  simp [unitPhase,abs_of_pos h,h.ne']
lemma phase_scale {x : ℝ} (h : 0 < x) (z : ℂ) : unitPhase (x*z) = unitPhase z := by
  rw [unitPhase_mul,phase_real h,one_mul]
lemma phase_conj {z : ℂ} (h : z ≠ 0) : unitPhase (conj z) = (unitPhase z)⁻¹ := by
  have e : unitPhase (conj z) * unitPhase z = 1 := by
    rw [← unitPhase_mul,mul_comm,Complex.mul_conj]
    exact phase_real (normSq_pos.mpr h)
  exact eq_inv_of_mul_eq_one_left e

private lemma two_phase (x : ℝ) : unitPhase ((2:ℂ)^ix x) = turn (x * Real.log 2) := by
  have e : (2:ℂ)^ix x = turn (x * Real.log 2) := by
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),turn,ix,ix,
        ofReal_mul,ofReal_log (by norm_num),ofReal_ofNat]
    congr 1
    ring
  rw [e,unitPhase,turn_norm,ofReal_one,div_one]

private def U (x : ℝ) := unitPhase (Gamma (ix x))
private lemma gamma_ne {x : ℝ} (hx : 0 < x) : Gamma (ix x) ≠ 0 := by
  apply Gamma_ne_zero
  intro n h
  have := congrArg im h
  simp [ix,hx.ne'] at this

private lemma half_phase {x : ℝ} (hx : 0 < x) :
    unitPhase (Gamma (1/2 - ix x)) = (U (2*x) * turn (-(2*x) * Real.log 2) / U x)⁻¹ := by
  have h := Complex.Gamma_mul_Gamma_add_half (ix x)
  have hp : 1/2-ix x = conj (ix x+1/2) := by simp [ix,map_ofNat]; ring
  have hn : Gamma (ix x+1/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num [ix])
  rw [hp,Gamma_conj,phase_conj hn,
    show Gamma (ix x+1/2) = _ from (eq_div_iff (gamma_ne hx)).mpr ((mul_comm _ _).trans h),
    show 1-2*ix x = 1 + ix (-(2*x)) by simp [ix];ring,
    cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),cpow_one,
    show 2*ix x = ix (2*x) by simp [ix,mul_assoc],
    unitPhase_div,unitPhase_mul,unitPhase_mul,unitPhase_mul,two_phase,
    phase_real (Real.sqrt_pos.mpr Real.pi_pos),
    show unitPhase 2 = 1 by simpa using phase_real (by norm_num : (0:ℝ)<2),one_mul,mul_one]
  rfl

def gammaPart (l m : ℝ) :=
  (2:ℂ)^ix (l+m)*Gamma (ix m)/Gamma (-ix l)*Gamma (1/2-ix (l+m))

private def remPhase (x : ℝ) := U x / turn (gammaAngle x)

private lemma gamma_identity {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    unitPhase (gammaPart l m) / turn (δ l m) =
      -I * (remPhase m * remPhase l * remPhase (l+m) / remPhase (2*(l+m))) := by
  have hs := add_pos hl hm
  have ang : (l+m)*Real.log 2 + gammaAngle m + gammaAngle l + gammaAngle (l+m)
      - (gammaAngle (2*(l+m)) + -(2*(l+m))*Real.log 2) - δ l m = -(Real.pi/2) := by
    unfold gammaAngle δ
    rw [Real.log_div (by positivity) hs.ne',Real.log_div (by positivity) hs.ne',
      Real.log_mul (by norm_num) hs.ne',Real.log_mul (by norm_num) hl.ne',
      Real.log_mul (by norm_num) hm.ne']
    ring
  have a := congrArg turn ang
  simp only [turn_add,turn_sub] at a
  rw [show turn (-(Real.pi/2)) = -I by
    simp [turn,ix,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]] at a
  rw [gammaPart,unitPhase_mul,unitPhase_div,unitPhase_mul,two_phase,
    show -ix l = conj (ix l) by simp [ix],Gamma_conj,phase_conj (gamma_ne hl),
    half_phase hs,← a]
  unfold remPhase U
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp [turn_ne]

lemma gamma_part_limit {l m : ℝ} (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => unitPhase (gammaPart (n*l) (n*m)) / turn (δ (n*l) (n*m))) atTop
      (𝓝 (-I)) := by
  have aux {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n : ℝ => remPhase (n*x)) atTop (𝓝 1) :=
    (show Tendsto remPhase atTop (𝓝 1) from imaginary_phase).comp (tendsto_id.atTop_mul_const hx)
  have hs := add_pos (hm.trans hl) hm
  have e := ((((aux hm).mul (aux (hm.trans hl))).mul (aux hs)).div
    (aux (mul_pos two_pos hs)) one_ne_zero).const_mul (-I)
  simp only [div_one,mul_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [gamma_identity (mul_pos hn (hm.trans hl)) (mul_pos hn hm),Pi.div_apply,mul_left_comm n 2, mul_add n]
end Clock.BD
