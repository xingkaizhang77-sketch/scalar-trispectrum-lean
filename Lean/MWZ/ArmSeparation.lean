module
public import MWZ.ArmRate
/-! Compare the local and nonlocal magnitudes on a common parameter ray.
No oscillatory real part or difference-frequency coefficient is divided out. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

open Clock.Paper MWZ.Spectrum
variable {l m k r Λ α c : ℝ}

def middle (α Λ c l m k r : ℝ) :=
  AppendixA.mixed (AppendixA.prefactor α Λ m k k r r) c l m
def seed (α Λ c l m k r : ℝ) :=
  Paper.collapsedNorm α Λ m k k r r*(4/Real.pi)*(Real.pi/4)*Clock.amplitude (1-c) l m ^ 2

lemma plus_vertex (hm : 0<m) (hl : m<l) (hc : 0<c) (hn : c<1) :
    Clock.V (↑(1-c:ℝ)) (ix l) (ix m) ≠ 0 := by
  have a : ix m * (ix m - ix l) = (↑(m*(l-m)):ℂ) := by
    simp only [ix,ofReal_mul,ofReal_sub]
    linear_combination ((m:ℂ)^2-m*l)*I_sq
  have z : 0<l-m := sub_pos.mpr hl
  have v : 0<c*(1+2*(1-c)*l^2/(m*(l-m))) := by
    have d := sub_pos.mpr hn
    positivity
  rw [Clock.V,a,phase_sq]
  convert ofReal_ne_zero.mpr v.ne' using 1
  push_cast
  ring

lemma low_limit (α c : ℝ) (hΛ : 0<Λ) (hm : 0<m) (hl : m<l) (hk : 0<k) (hr : 0<r) :
    Tendsto (fun n : ℝ => (n:ℂ)*low α Λ c (n*l) (n*m) k r)
        atTop (𝓝 (seed α Λ c l m k r:ℂ)) := by
  have a := (AppendixA.component_limits c l m hm hl _
    (AppendixA.prefactor_limit α Λ m k k r r hΛ hm hk hk hr hr)).1
  have e := (diff_decay α c hΛ hl hm)
  have t' : Tendsto (fun n : ℝ => conj ((n:ℂ)*extra α Λ c (n*l) (n*m) (n*m))) atTop
      (𝓝 (conj (0:ℂ))) := continuous_star.continuousAt.tendsto.comp e
  have t := t'.const_mul (2*(envelope k r:ℂ))
  simp only [map_mul,conj_ofReal,map_zero,mul_zero] at t
  have d := a.sub t
  rw [sub_zero] at d
  apply d.congr
  intro n
  rw [low,finite]
  ring

lemma middle_small (α c : ℝ) (hΛ : 0<Λ) (hm : 0<m) (hl : m<l) (hk : 0<k) (hr : 0<r) :
    Tendsto (fun n : ℝ => n^3 * ‖middle α Λ c (n*l) (n*m) k r‖^2 / Clock.decay (n*m))
      atTop (𝓝 0) := by
  have a := (AppendixA.component_limits c l m hm hl _
    (AppendixA.prefactor_limit α Λ m k k r r hΛ hm hk hk hr hr)).1
  have y := a.norm.mul (printed_high α c hΛ (hm.trans hl) hm hl.ne' hk hr).norm
  rw [norm_zero,mul_zero] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : 0<Clock.decay (n*m) := Real.exp_pos _
  rw [middle,(AppendixA.geometric _ _ _ _ (mul_pos hn hm)).2,
    Real.sq_sqrt (by positivity),norm_mul,norm_div,norm_mul,norm_pow,norm_real,
    Real.norm_of_nonneg hn.le,norm_real,Real.norm_of_nonneg hd.le]
  ring

theorem separate (ha : α ≠ 0) (hΛ : 0<Λ) (hm : 0<m) (hl : m<l)
    (hk : 0<k) (hr : 0<r) (hc : 0<c) (hn : c<1)
    (hz : Clock.amplitude (1-c) l m ≠ 0) :
    ∀ᶠ n : ℝ in atTop, ‖middle α Λ c (n*l) (n*m) k r‖ <
        Real.sqrt (‖low α Λ c (n*l) (n*m) k r‖ * ‖high α Λ c (n*l) (n*m) k r‖) := by
  have a := (low_limit α c hΛ hm hl hk hr).norm
  have b := high_rate α c hΛ (hm.trans hl) hm hl.ne' hk hr
  have d := middle_small α c hΛ hm hl hk hr
  have z : 0<seed α Λ c l m k r := by
    rw [seed,Paper.collapsed_norm _ _ _ _ _ _ _ hΛ hm hk hk hr hr]
    positivity
  have f := rate_positive ha hΛ (hm.trans hl) hm hl.ne' hc hn (plus_vertex hm hl hc hn)
  have u : 0 < envelope k r := by unfold envelope; positivity
  rw [norm_real,Real.norm_of_nonneg z.le] at a
  have v := d.eventually_lt (a.mul b) (by positivity)
  filter_upwards [v,eventually_gt_atTop 0] with n h hn'
  have hd : 0<Clock.decay (n*m) := Real.exp_pos _
  rw [norm_mul,norm_real,Real.norm_of_nonneg hn'.le] at h
  rw [← Real.sqrt_sq (norm_nonneg (middle α Λ c (n*l) (n*m) k r))]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (show 0≤n^3/Clock.decay (n*m) by positivity)
  convert h using 1 <;> ring

end MWZ.Arm
