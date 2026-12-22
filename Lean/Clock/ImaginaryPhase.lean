module
public import Clock.UnitPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Phase of the Gamma function on the imaginary axis. Euler's finite
product gives a sum of angles. On every unit interval the trapezoidal
error is bounded by the change in the derivative, so the total error is
bounded independently of the number of factors. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock
namespace EulerPhase
open Real

def angle (x t : ℝ) := π/2 - arctan (t/x)
def slopeAt (x t : ℝ) := -x / (t^2 + x^2)
def primitive (x t : ℝ) := t * angle x t + x/2 * log (t^2 + x^2)

variable {x : ℝ}

lemma angle_deriv (hx : 0 < x) (t : ℝ) :
    HasDerivAt (angle x) (slopeAt x t) t := by
  apply ((((hasDerivAt_id' t).div_const x).arctan).const_sub (π/2)).congr_deriv
  unfold slopeAt
  field_simp
  ring

lemma primitive_deriv (hx : 0 < x) (t : ℝ) :
    HasDerivAt (primitive x) (angle x t) t := by
  have d := (((hasDerivAt_id' t).pow 2).add_const (x^2)).log (by simp; positivity)
  apply (((hasDerivAt_id' t).mul (angle_deriv hx t)).add (d.const_mul (x/2))).congr_deriv
  simp only [slopeAt,Pi.pow_apply]
  ring

lemma slope_mono (hx : 0 < x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    slopeAt x a ≤ slopeAt x b := by
  unfold slopeAt
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hx.le (by positivity)
    (add_le_add_left (pow_le_pow_left₀ ha hab 2) _)

lemma trapezoid (hx : 0 < x) {a : ℝ} (ha : 0 ≤ a) :
    |primitive x (a+1) - primitive x a - (angle x a + angle x (a+1))/2| ≤
      slopeAt x (a+1) - slopeAt x a := by
  let u := fun t : ℝ => t-a-1/2
  let g := fun t => primitive x t - u t * angle x t + (u t)^2 * slopeAt x a / 2
  have dg (t : ℝ) : HasDerivAt g (u t * (slopeAt x a - slopeAt x t)) t := by
    have du : HasDerivAt u 1 t := ((hasDerivAt_id' t).sub_const a).sub_const (1/2)
    apply (((primitive_deriv hx t).sub (du.mul (angle_deriv hx t))).add
      (((du.pow 2).mul_const (slopeAt x a)).div_const 2)).congr_deriv
    ring
  obtain ⟨t,⟨ht,ht'⟩,e⟩ := exists_hasDerivAt_eq_slope g _ (show a < a+1 by linarith)
    (fun t _ => (dg t).continuousAt.continuousWithinAt) (fun t _ => dg t)
  rw [show a+1-a = 1 by ring,div_one] at e
  rw [show primitive x (a+1) - primitive x a - (angle x a + angle x (a+1))/2 =
    g (a+1)-g a by unfold g u; ring,← e,abs_mul,
    abs_of_nonpos (sub_nonpos.mpr (slope_mono hx ha ht.le))]
  have hu : |u t| ≤ 1 := by unfold u; rw [abs_le]; constructor <;> linarith
  have h := slope_mono hx (ha.trans ht.le) ht'.le
  exact (mul_le_of_le_one_left (by linarith [slope_mono hx ha ht.le]) hu).trans (by linarith)

def sumAngles (x : ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), angle x j
def approx (x : ℝ) (t : ℝ) :=
  primitive x t - primitive x 0 + (angle x 0 + angle x t)/2

lemma sum_bound (hx : 0 < x) (n : ℕ) :
    |approx x n - sumAngles x n| ≤ slopeAt x n - slopeAt x 0 := by
  induction n with
  | zero =>
    simp only [approx,sumAngles, Nat.cast_zero, Nat.zero_add, Finset.sum_range_one]
    ring_nf
    simp
  | succ n ih =>
    have h := trapezoid hx (Nat.cast_nonneg n)
    rw [abs_le] at h ih ⊢
    unfold approx sumAngles at *
    rw [Finset.sum_range_succ, Nat.cast_succ]
    constructor <;> linarith

lemma approx_limit (hx : 0 < x) :
    Tendsto (fun n : ℕ => x * log n - approx x n) atTop (𝓝 (gammaAngle x)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => x/(n:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ht,
      (eventually_gt_atTop 0).mono fun _ hn => div_pos hx (Nat.cast_pos.mpr hn)⟩
  have ha (n : ℕ) (hn : 0 < n) : angle x n = arctan (x/n) := by
    rw [angle, ← arctan_inv_of_pos (div_pos (Nat.cast_pos.mpr hn) hx), inv_div]
  have h₁ : Tendsto (fun n : ℕ => n * angle x n) atTop (𝓝 x) := by
    have d := ((hasDerivAt_arctan 0).tendsto_slope_zero_right.comp hi).const_mul x
    simp only [Function.comp_def, zero_add, arctan_zero, sub_zero, smul_eq_mul] at d
    norm_num at d
    apply d.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ha n hn]
    field_simp
  have h₂ : Tendsto (fun n : ℕ => angle x n) atTop (𝓝 0) := by
    have d := continuous_arctan.continuousAt.tendsto.comp (hi.mono_right nhdsWithin_le_nhds)
    rw [arctan_zero] at d
    apply d.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ha n hn).symm
  have h₃ : Tendsto (fun n : ℕ => log (1+(x/(n:ℝ))^2)) atTop (𝓝 0) := by
    simpa using (((hi.mono_right nhdsWithin_le_nhds).pow 2).const_add 1).log (by norm_num)
  have e := (((h₁.neg.sub (h₃.const_mul (x/2))).add_const (x*log x)).sub
    ((h₂.const_add (π/2)).div_const 2))
  rw [show -x - x/2*0 + x*log x - (π/2+0)/2 = gammaAngle x by unfold gammaAngle; ring] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : log ((n:ℝ)^2+x^2) = 2*log n + log (1+(x/n)^2) := by
    rw [show (n:ℝ)^2+x^2 = (n:ℝ)^2*(1+(x/n)^2) by field_simp,
      log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat]
  simp only [approx,primitive,hl,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_add,log_pow,Nat.cast_ofNat,show angle x 0 = π/2 by simp [angle]]
  ring

open Complex

lemma unit_exp_ix (a : ℝ) : unitPhase (Complex.exp (ix a)) = Complex.exp (ix a) := by
  simp [unitPhase,ix]

lemma phase_factor (hx : 0 < x) (t : ℝ) :
    unitPhase (ix x + t) = Complex.exp (ix (angle x t)) := by
  let b := x * Real.sqrt (1 + (t/x)^2)
  have hb : 0 < b := by unfold b; positivity
  have he : ix x + t = b * Complex.exp (ix (angle x t)) := by
    rw [ix,ix, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,angle,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    unfold b
    push_cast
    have hs := ofReal_ne_zero.mpr (show Real.sqrt (1+(t/x)^2) ≠ 0 by positivity)
    have hx' := ofReal_ne_zero.mpr hx.ne'
    generalize (↑(Real.sqrt (1+(t/x)^2)):ℂ) = r at hs ⊢
    field_simp
    ring
  rw [he, unitPhase_mul, unit_exp_ix, show unitPhase b = 1 by
    rw [unitPhase, norm_real, Real.norm_of_nonneg hb.le, div_self (ofReal_ne_zero.mpr hb.ne')], one_mul]

lemma phase_prod (hx : 0 < x) (n : ℕ) :
    unitPhase (∏ j ∈ Finset.range (n+1), (ix x + j)) = Complex.exp (ix (sumAngles x n)) := by
  induction n with
  | zero => simpa [sumAngles] using phase_factor hx 0
  | succ n ih =>
    rw [Finset.prod_range_succ, unitPhase_mul, ih, ← ofReal_natCast, phase_factor hx,
      ← Complex.exp_add]
    unfold sumAngles ix
    rw [Finset.sum_range_succ (n := n+1), ofReal_add, add_mul]

lemma phase_seq (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    unitPhase (GammaSeq (ix x) n) =
      Complex.exp (ix (x * Real.log n - sumAngles x n)) := by
  have h₁ : (n:ℂ)^ix x = Complex.exp (ix (x*Real.log n)) := by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),ix,ix,
      ofReal_mul,ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
    ring_nf
  have h₂ : unitPhase (n.factorial:ℂ) = 1 := by
    rw [unitPhase,Complex.norm_natCast,ofReal_natCast,div_self (Nat.cast_ne_zero.mpr
      (Nat.factorial_pos n).ne')]
  rw [Complex.GammaSeq,unitPhase_div,unitPhase_mul,h₁,unit_exp_ix,h₂,mul_one,phase_prod hx,
    ← Complex.exp_sub,ix,ix,ix,ofReal_sub,sub_mul]

lemma phase_bound (hx : 1 ≤ x) :
    ‖unitPhase (Complex.Gamma (ix x)) / Complex.exp (ix (gammaAngle x)) - 1‖ ≤ 2 / x := by
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hne : Complex.Gamma (ix x) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k h
    have e := congrArg im h
    simp [ix,hx'.ne'] at e
  have hg := Complex.GammaSeq_tendsto_Gamma (ix x)
  have hp := hg.div hg.norm.ofReal (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hl := (((approx_limit hx').ofReal.mul_const I).cexp)
  apply le_of_tendsto (((hp.div hl (Complex.exp_ne_zero _)).sub_const 1).norm)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ‖unitPhase (Complex.GammaSeq (ix x) n) /
    Complex.exp (ix (x*Real.log n - approx x n)) - 1‖ ≤ 2/x
  rw [phase_seq hx' n hn, ← Complex.exp_sub,
    show ix (x*Real.log n - sumAngles x n) - ix (x*Real.log n - approx x n) =
      ix (approx x n - sumAngles x n) by simp only [ix, ofReal_sub]; ring]
  have h : ‖ix (approx x n - sumAngles x n)‖ ≤ 1/x := by
    rw [ix, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    apply (sum_bound hx' n).trans
    have h₀ : slopeAt x 0 = -1/x := by simp only [slopeAt, zero_pow, zero_add,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]; field_simp
    rw [h₀,neg_div]
    have ht : slopeAt x n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  apply (Complex.norm_exp_sub_one_le (h.trans (div_le_one_of_le₀ hx hx'.le))).trans
  rw [div_eq_mul_one_div (2:ℝ) x]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end EulerPhase

/-- The phase of Γ(ix) after division by the leading oscillatory exponential. -/
theorem imaginary_phase :
    Tendsto (fun x : ℝ => unitPhase (Complex.Gamma (ix x)) /
      Complex.exp (ix (gammaAngle x))) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun _ hx => EulerPhase.phase_bound hx)
    (tendsto_const_nhds.div_atTop tendsto_id)
end Clock
