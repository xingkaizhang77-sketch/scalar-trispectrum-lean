module
public import MWZ.CommonSourceMode
/-! The finite common observation time leaves two explicit powers.  The
remainder is uniform whenever the soft momentum times the cutoff is at most one. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.FiniteCollapsed

private lemma scalar_estimate {A D E J k s : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hk : 0<k) (hs : 0<s) (h : k*s ≤ 1) :
    s^((3:ℝ)/2)*A*(E*k*s^4) + s^((3:ℝ)/2)*(D*(k*s)^2)*(J*s^3) ≤
      (A*E+D*J)*k*s^((3:ℝ)/2)*s^4 := by
  have d := mul_le_mul_of_nonneg_left h
    (show 0 ≤ D*J*k*s^((3:ℝ)/2)*s^4 by positivity)
  linarith only [d]

theorem density_estimate (p : Model) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {k : ℝ}, 0<k → ∀ (a : Bool) {y : ℝ}, y<0 → k*(-y) ≤ 1 →
    ‖density (pastMode p k a) (delta p k) y - profile p k a y‖ ≤
      M*k*(-y)^((3:ℝ)/2) := by
  obtain ⟨A,D,hA,hD,hd⟩ := mode_bounds p
  refine ⟨A*(3+‖sourceB p‖)+D*‖C p‖, by positivity, fun {k} hk a {y} hy h => ?_⟩
  have ry := neg_pos.mpr hy
  have nw : ‖C p * Bulk.power (ix (-p.l)) y * (y:ℂ)^3‖ = ‖C p‖ * (-y)^3 := by
    rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonpos hy.le,Bulk.power,
      norm_cpow_eq_rpow_re_of_pos ry]
    simp [ix]
  have h₁ := mul_le_mul (hd k hk a y hy).1 (delta_estimate p hk hy h)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (hd k hk a y hy).2 nw.le (norm_nonneg _) (by positivity)
  rw [profile_eq p hk a hy,density,←sub_div,norm_div,norm_pow,norm_real,
      Real.norm_of_nonpos hy.le,div_le_iff₀ (pow_pos ry 4)]
  generalize hc : C p * Bulk.power (ix (-p.l)) y * (y:ℂ)^3 = r at h₁ h₂ ⊢
  rw [show pastMode p k a y * delta p k y - peak p k a y*r =
     pastMode p k a y * (delta p k y-r) + (pastMode p k a y - peak p k a y)*r by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add h₁ h₂).trans (scalar_estimate hD (norm_nonneg _) hk ry h)

private lemma profile_at_zero (p : Model) (k : ℝ) (a : Bool) :
    profile p k a 0 = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  have h : z p u-1 ≠ 0 := by
    intro h
    have s := z_re p u
    rw [sub_eq_zero.mp h] at s
    norm_num at s
  rw [Bulk.power,neg_zero,ofReal_zero,zero_cpow h,mul_zero]

theorem tail_estimate (p : Model) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {k : ℝ}, 0<k → ∀ (a : Bool) {b : ℝ}, b<0 → k*(-b) ≤ 1 →
    ‖tail p k a b - mainTail p k a b‖ ≤ M*k*(-b)^((3:ℝ)/2)*(-b) := by
  obtain ⟨M,hM,d⟩ := density_estimate p
  refine ⟨M,hM,fun {k} hk a {b} hb h => ?_⟩
  have rb := neg_pos.mpr hb
  rw [←profile_integral p k a b hb,tail,←intervalIntegral.integral_sub
    (basic_int p hk a hb) (profile_int p k a hb),
    show -b = |(0:ℝ)-b| by rw [zero_sub,abs_of_pos rb]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le hb.le] at hy
  rw [zero_sub,abs_of_pos rb]
  rcases hy.2.eq_or_lt with rfl | ny
  · rw [profile_at_zero,density,ofReal_zero,zero_pow (by decide),div_zero,sub_zero,norm_zero]
    positivity
  · have yy := neg_le_neg hy.1.le
    exact (d hk a ny ((mul_le_mul_of_nonneg_left yy hk.le).trans h)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (neg_nonneg.mpr ny.le) yy
        (by norm_num)) (mul_nonneg hM hk.le))

/-- The error divided by the shared |b|^(3/2) envelope vanishes. -/
theorem tail_expansion (p : Model) {k : ℝ} (hk : 0<k) (a : Bool) :
    Tendsto (fun b : ℝ => (tail p k a b - mainTail p k a b) / (↑(-b):ℂ)^(3/2:ℂ))
      future (𝓝 0) := by
  obtain ⟨M,_,d⟩ := tail_estimate p
  have w : Tendsto (fun b : ℝ => -b) future (𝓝 0) := by
    simpa using (show Tendsto id future (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).neg
  have wk (x : ℝ) : Tendsto (fun b : ℝ => x*(-b)) future (𝓝 0) := by
    simpa using w.const_mul x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (wk (M*k))
  filter_upwards [self_mem_nhdsWithin, (wk k).eventually (ge_mem_nhds one_pos)] with b hb h
  have rb := neg_pos.mpr (show b<0 from hb)
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos rb,show ((3/2:ℂ)).re=3/2 by norm_num,
    div_le_iff₀ (Real.rpow_pos_of_pos rb _)]
  exact (d hk a hb h).trans (le_of_eq (by ring))
end MWZ.CommonBC
