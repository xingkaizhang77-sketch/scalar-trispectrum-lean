module
public import MWZ.MomentMixed
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

open MWZ.Span
variable {c h : ℝ} {m : ℕ}
lemma power_small {a : ℝ} (ha : 0<a) :
    Tendsto (fun h : ℝ => h^a) pos0 (𝓝 0) := by
  simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow ha.ne'] using
    ((continuousAt_id.rpow_const (p:=a) (Or.inr ha.le) :
        ContinuousAt (fun h : ℝ => h^a) 0).continuousWithinAt (s:=Ioi 0))

lemma slow {d : ℕ} (hm : 8*d<m) (_hc : 0<c) :
    Tendsto (fun h => h^((1:ℝ)/8)/(path m c h/2)^d) pos0 (𝓝 0) := by
  have a : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have g : 0 < (1:ℝ)/8 - 1/(m:ℝ)*↑d := by
    have b : 8*(d:ℝ)<m := by exact_mod_cast hm
    rw [sub_pos,one_div,inv_mul_eq_div,div_lt_div_iff₀ a (by norm_num)]
    linarith
  have u := (power_small g).div_const ((c/2)^d)
  rw [zero_div] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have j := mem_Ioi.mp hh
  rw [Real.rpow_sub j,Real.rpow_mul_natCast j.le,path]
  rw [show c*h^(1/(m:ℝ))/2=c/2*h^(1/(m:ℝ)) by ring,mul_pow]
  ring

lemma pays (hm : 1<m) (hc : 0<c) :
    ∀ᶠ h in pos0, h ≤ path m c h/2 ∧ path m c h/2 ≤ 1 := by
  have hm' : 1<(m:ℝ) := by exact_mod_cast hm
  have a := power_small (show 0<(1:ℝ)-1/(m:ℝ) from sub_pos.mpr (one_div_lt_one_div_of_lt
    one_pos hm' |>.trans_eq (by norm_num)))
  filter_upwards [a.eventually (gt_mem_nhds (half_pos hc)),
    (shrinks (zero_lt_one.trans hm) hc).eventually (Ioo_mem_nhdsGT one_pos),
    self_mem_nhdsWithin] with h he hv hh
  rw [Real.rpow_sub (mem_Ioi.mp hh),Real.rpow_one] at he
  have l := (div_lt_iff₀ (Real.rpow_pos_of_pos (mem_Ioi.mp hh) _)).mp he
  exact ⟨by unfold path; linarith,by linarith [hv.2]⟩

lemma damped {n : ℕ} (d : ℕ) {e : ℝ} (he : 0<e) (le : e≤1) (y : Times n) :
    ‖Tilt.switch e y‖ * rad y ^d ≤ (Nat.factorial d : ℝ)*Real.exp 1/e^d := by
  have t := norm_nonneg y
  have u := (div_le_iff₀ (show (0:ℝ) < Nat.factorial d by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (show 0 ≤ e*(1+‖y‖) by positivity) d)
  rw [mul_pow,show e*(1+‖y‖) = e+e*‖y‖ by ring,Real.exp_add] at u
  rw [Tilt.switch,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have r := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Tilt.above y) he.le))
  unfold rad
  apply (mul_le_mul_of_nonneg_right r (by positivity : 0≤(1+‖y‖)^d)).trans
  rw [Real.exp_neg,le_div_iff₀ (by positivity)]
  calc
    _ = (Real.exp (e*‖y‖))⁻¹ * (e^d*(1+‖y‖)^d) := by ring
    _ ≤ (Nat.factorial d : ℝ)*Real.exp e :=
      (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by
        have := Real.exp_pos (e*‖y‖)
        field_simp)
    _ ≤ _ := by gcongr

end MWZ.Moment

