module
public import MWZ.QuarticPast
public import MWZ.TriadSoft
/-! Normalized light leg on the real branch, including its error relative to the clock envelope. The initial half-plane lemma follows ReturnLeg.lean. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

theorem half_plane (z : ℂ) (hz : z.re ≤ 0) :
    ‖(1-z)*exp z - 1‖ ≤ ‖z‖^2/2 := by
  let F (t : ℝ) := (1-t*z)*exp (t*z)
  let G (t : ℝ) := -(t:ℂ)*z^2 * exp (t*z)
  have d (t : ℝ) : HasDerivAt F (G t) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const z
    apply ((h.const_sub 1).mul h.cexp).congr_deriv
    simp [G]
    ring
  have c : Continuous G := by unfold G; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable (0:ℝ) 1)
  simp [F] at e
  rw [←e]
  have n : ‖∫ t in (0:ℝ)..1, G t‖ ≤ ∫ t in (0:ℝ)..1, t*‖z‖^2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards with t ht
      have ht' : 0≤t := ht.1.le
      simp only [G,norm_mul,norm_neg,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg ht',norm_exp,
        mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht' hz))
    · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const,integral_id] at n
  apply n.trans_eq
  ring


def L (a : Bool) (k t : ℝ) := (k:ℂ)^3 * (Dyson.leg k a).f t
def N : ℂ := extNorm 1
def R (p : Model) (k : ℝ) := (k:ℂ)^3 * External.softScale p k
def D (p : Model) (a : Bool) (k t : ℝ) := (L a k t - N)/R p k

variable (p : Model) (a : Bool) {k t : ℝ} (hk : 0<k)
include hk
lemma R_norm : ‖R p k‖ = k ^ (3/2:ℝ) := by
  rw [R,External.scale p hk,norm_mul,External.amp_unit _ hk,norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hk _),mul_one]

lemma R_ne : R p k ≠ 0 :=
  norm_pos_iff.mp ((R_norm p hk).symm ▸ Real.rpow_pos_of_pos hk _)

lemma L_error (t : ℝ) : ‖L a k t - N‖ ≤ k^2 * t^2 / 4 := by
  let z := -I*k*Dyson.branchSign a*t
  have e : z.re ≤ 0 := by cases a <;> simp [z,Dyson.branchSign]
  have n := ofReal_ne_zero.mpr hk.ne'
  have r : L a k t - N = ((1-z)*exp z-1)/2 := by
    simp only [L,Dyson.leg,Bulk.external,light,plane,z,N,extNorm,ofReal_one]
    field_simp
    ring
  have s : ‖Dyson.branchSign a‖=1 := by cases a <;> simp [Dyson.branchSign]
  rw [r,norm_div,Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (half_plane z e) (by norm_num : (0:ℝ)≤2)).trans_eq
  simp only [z,norm_mul,norm_neg,norm_I,s,one_mul,mul_one,norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

lemma D_bound (t : ℝ) : ‖D p a k t‖ ≤ k^(1/2:ℝ)*(t^2/4) := by
  rw [D,norm_div,R_norm p hk,div_le_iff₀ (by positivity)]
  apply (L_error a hk t).trans_eq
  rw [mul_right_comm,← Real.rpow_add hk,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
  ring

omit hk in
theorem D_zero (t : ℝ) : Tendsto (fun k => D p a k t) pos0 (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => k ^ (1/2:ℝ)) pos0 (𝓝 0) := by
    simpa using ((continuousAt_id (x:=(0:ℝ))).rpow_const
      (Or.inr (show (0:ℝ)≤1/2 by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
  apply squeeze_zero_norm' _ (by simpa using h.mul_const (t^2/4) :
    Tendsto (fun k => k^(1/2:ℝ)*(t^2/4)) pos0 (𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with k hk using D_bound p a hk t
end MWZ.Quartic
