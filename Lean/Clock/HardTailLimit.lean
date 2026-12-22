module
public import Clock.HardTailSource
/-! The scaled source moments, obtained from the Abel transform rather than
a stationary-phase ansatz for the mixed line. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private def rise (w : ℝ) : ℕ → ℂ
  | 0 => 1
  | j+1 => rise w j*(s w+2+j)

private lemma gamma_rise (w : ℝ) (j : ℕ) :
    Gamma (s w + ↑(j+2:ℕ)) = Gamma (1/2+ix w)*rise w j := by
  induction j with
  | zero =>
    rw [show s w + ↑(0+2:ℕ) = 1/2+ix w by unfold s;push_cast;ring,rise,mul_one]
  | succ j h =>
    have hn : s w+↑(j+2:ℕ) ≠ 0 := by
      apply ne_of_apply_ne Complex.re
      norm_num [s,ix]
      linarith [show 0 ≤ (j:ℝ) by positivity]
    rw [show s w + ↑(j.succ+2:ℕ) = (s w+↑(j+2:ℕ))+1 by push_cast;ring,
      Gamma_add_one _ hn,h,rise]
    push_cast
    ring

private lemma rise_limit (w : ℝ) (j : ℕ) :
    Tendsto (fun n : ℝ => rise (n*w) j / (n:ℂ)^j) atTop (𝓝 ((ix w)^j)) := by
  induction j with
  | zero => simp [rise]
  | succ j h =>
    have e := h.mul (((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.mul_const
      ((1:ℂ)/2+j)).const_add (ix w))
    rw [ofReal_zero,zero_mul,add_zero,← pow_succ] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne := ofReal_ne_zero.mpr hn.ne'
    simp only [rise,s,ix,ofReal_mul,ofReal_inv,pow_succ]
    field_simp
    ring

lemma scaled_shape (w : ℝ) (hw : 0 < w) (p q r : ℂ) :
    Tendsto (fun n : ℝ => (n:ℂ)⁻¹*shapeTerm (n*w) r p q) atTop (𝓝 (ix w)) := by
  have e : Tendsto (fun n : ℝ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have h : ix w ≠ 0 := by simp [ix,hw.ne']
  have t := ((e.const_mul (1/2+(1/r+1/p+1/q))).const_add (ix w)).add
    (((e.pow 2).div ((e.const_mul (3/2)).const_sub (ix w))
      (by simpa using h)).mul_const (1/(r*p*q)))
  simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,
    zero_mul,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne := ofReal_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply]
  rw [show ix w-3/2*(n:ℂ)⁻¹ = s (n*w)*(n:ℂ)⁻¹ by unfold s ix;push_cast;field_simp]
  unfold shapeTerm ix
  push_cast
  field_simp [s_ne]
  ring

/-- Every fixed moment of the direct forcing concentrates at the same
signed time x/n = w. Use w = λ−μ, k₁₂₃ = 1. -/
theorem forcing_limit (w : ℝ) (hw : 0 < w) (p q r : ℂ) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (j : ℕ) :
    Tendsto (fun n : ℝ => sourceValue (n*w) p q r (j+2) /
      ((n:ℂ)^j*Q (n*w) r p q)) atTop (𝓝 (-((w:ℂ)^j)/(p*q))) := by
  have ho : ix w ≠ 0 := by simp [ix,hw.ne']
  have h : Tendsto (fun n : ℝ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hu := (h.const_mul (1+r*(1/2+j))).const_add (r*ix w)
  rw [mul_zero,add_zero] at hu
  have a := ((((rise_limit w j).const_mul ((-I)^(j+2))).mul hu).div_const (r*p*q)).div
    (scaled_shape w hw p q r) ho
  have phase : (-I)^(j+2)*ix w^j = -((w:ℂ)^j) := by
    rw [pow_add,show (-I)^2 = -1 by simp [I_sq],mul_right_comm,← mul_pow]
    rw [show -I * ix w = w by unfold ix; rw [neg_mul, mul_left_comm, ← sq,I_sq];ring]
    ring
  rw [phase,show -((w:ℂ)^j)*(r*ix w)/(r*p*q)/ix w = -((w:ℂ)^j)/(p*q) by field_simp] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0, (BD.q_limit w hw r p q).eventually
    (lt_mem_nhds (by positivity : 0 < 2*Real.pi*w^2))] with n hn hnQ
  have hne := ofReal_ne_zero.mpr hn.ne'
  let B := 2*Complex.sinh (angle (n*w))*Gamma (1/2+ix (n*w))
  have eq : Q (n*w) r p q = B*shapeTerm (n*w) r p q := rfl
  have nz : B*shapeTerm (n*w) r p q ≠ 0 := by
    intro hz
    simp [eq,hz] at hnQ
  obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp nz
  rw [eq,sourceValue,gamma_rise,
    show 1+r*(s (n*w)+↑(j+2:ℕ))=(n:ℂ)*(r*ix w+(n:ℂ)⁻¹*(1+r*(1/2+j))) by
      unfold s ix;push_cast;field_simp;ring]
  rw [show 2*Complex.sinh (angle (n*w))*(-I)^(j+2)*(Gamma (1/2+ix (n*w))*rise (n*w) j) =
      B*((-I)^(j+2)*rise (n*w) j) by unfold B;ring]
  simp only [Pi.div_apply]
  field_simp

theorem forcing_centered (w : ℝ) (hw : 0 < w) (p q r : ℂ) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (j : ℕ) :
    Tendsto (fun n : ℝ => (sourceValue (n*w) p q r (j+1+2) -
      n*w*sourceValue (n*w) p q r (j+2)) / ((n:ℂ)^(j+1)*Q (n*w) r p q))
      atTop (𝓝 0) := by
  have a := (forcing_limit w hw p q r hp hq hr (j+1)).sub
    ((forcing_limit w hw p q r hp hq hr j).const_mul (w:ℂ))
  rw [show -((w:ℂ)^(j+1))/(p*q)-w*(-((w:ℂ)^j)/(p*q)) = 0 by ring] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne := ofReal_ne_zero.mpr hn.ne'
  rw [sub_div,pow_succ,mul_right_comm ((n:ℂ)^j),← div_div]
  field_simp

end Clock.Bulk.SK
