module
public import MWZ.StripSix
/-! A second dilation cancels the h^6 term without its coefficient. The complex frequency, including a zero or repeated one, is preserved. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Spectrum MWZ.Wedge
variable (p : Model) (r : ℝ) {a e : ℝ}

open MWZ.Join
def moment (B : ℂ) (h : ℝ) := (h:ℂ)^6 * B
lemma scale_diff (B : ℂ) {h : ℝ} (hh : 0<h) :
    Join.diff (moment B) (4*h) = 8*Join.diff (moment B) h := by
  rw [Join.diff,Join.diff,ofReal_mul 4 (4*h),
    mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤4) (by positivity),Join.four]
  simp only [moment,ofReal_mul,ofReal_ofNat]
  ring

lemma scale_comb (B : ℂ) (L : List Labels) {h : ℝ} (hh : 0<h) :
    comb p r (Join.diff (moment B)) L (4*h) = 8*comb p r (Join.diff (moment B)) L h := by
  induction L generalizing h with
  | nil => exact scale_diff B hh
  | cons i L ih =>
    by_cases g : r = freqAt p i
    · simp only [comb,ite_eq_left g]
      exact ih hh
    simp only [comb,ite_eq_right g]
    rw [mul_left_comm (stretch _ _) 4,ih hh,ih (mul_pos (Join.positive _ _) hh)]
    ring
lemma scale_moment (B : ℂ) {h : ℝ} (hh : 0<h) :
    tone r 4 * Join.measured p r (moment B) (4*h) = 8*Join.measured p r (moment B) h := by
  have f : tone r (4*h) = tone r 4 * tone r h := by
    rw [tone,tone,tone,ofReal_mul]
    exact mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤4) hh.le _
  have n : tone r 4 ≠ 0 := norm_pos_iff.mp (by rw [modulus _ (by norm_num)];norm_num)
  rw [Join.measured,Join.measured,scale_comb p r B _ hh,f]
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination 8 * comb p r (Join.diff (moment B)) Finset.univ.toList h *
    (tone r h)⁻¹ * (modulated r)⁻¹ * (mul_inv_cancel₀ n)

def adjust (G : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :=
  (tone r 4 * G (4*x.1,x.2) - 8*G x)/(tone r 4-8)
theorem stable {G : ℝ × ℝ → ℂ} {z : ℂ} (g : Tendsto G joint (𝓝 z)) :
    Tendsto (adjust r G) joint (𝓝 z) := by
  have n : tone r 4 - 8 ≠ 0 := by
    intro t
    have b := modulus r (by norm_num : (0:ℝ)<4)
    rw [sub_eq_zero.mp t] at b
    norm_num at b
  have t := (((g.comp (dilation (by norm_num : (0:ℝ)<4))).const_mul (tone r 4)).sub
    (g.const_mul 8)).div_const (tone r 4 - 8)
  rw [← sub_mul,mul_div_cancel_left₀ _ n] at t
  exact t

theorem cancel {G : ℝ × ℝ → ℂ} (B : ℝ → ℂ) {z : ℂ} (g : Tendsto
    (fun x : ℝ × ℝ => G x - Join.measured p r (moment (B x.2)) x.1) joint (𝓝 z)) :
    Tendsto (adjust r G) joint (𝓝 z) := by
  apply (stable r g).congr'
  filter_upwards [start] with x hx
  simp only [adjust,mul_sub,scale_moment p r _ hx.1]
  ring

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))
variable (hz : K 0+K 1=0) (hp : 0<p.l) (ha : a<0) (he : 0<e) (he' : e≤1)
  (F : Cutoffs → ℝ → ℂ) (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)

include h0 h1 h2 h3 al hz hp ha he he' hf
theorem joint_limit :
    Tendsto (adjust r (readAt p a r F)) joint
      (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r)) := by
  have j := Even.isolate_strip p h2 h3 al hz hp ha he he' h0 h1 r F hf
  have u := compare_read p r (Even.strip p K a e) (fun b => moment (allSigns p K e b))
    (sixth p ha he he' h0 h1 h2 h3 al)
  apply cancel p r (allSigns p K e)
  simpa only [Even.stripRead,sub_add_sub_cancel,add_zero] using j.add u
end MWZ.Strip
