module
public import MWZ.ExchangeDirect
/-! The constant hard Taylor coefficient on the two branches. Under
rescaling, the integral of that reference has an extra real power.
A possible logarithmic finite part has exactly the same soft suppression. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReference
open MWZ.Window Clock.Bulk.SoftRetarded MWZ.External MWZ.Triad MWZ.Spectrum
variable {p : Model} {P : Bool → Wave} {v k t a b : ℝ} (hp : Physical p P)

def both (p : Model) (k t : ℝ) := centered p true t k - centered p false t k

include hp in
theorem dilates (ht : t<0) (hk : 0<k) :
    both p 1 (k*t) = SoftRetarded.scale k * both p k t := by
  have u := mul_neg_of_pos_of_neg hk ht
  have r : SoftRetarded.scale k * SoftRetarded.dilation k p.l = softScale p k := by
    rw [SoftRetarded.scale,SoftRetarded.dilation,softScale,← cpow_add _ _ (ofReal_ne_zero.mpr hk.ne')]
    congr 1
    ring
  have n : softScale p k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk.ne'))
  simp only [both,centered_eq hp _ u one_pos,centered_eq hp _ ht hk,
    External.measured,removed,rescale]
  simp only [SoftRetarded.dilation,softScale,ofReal_one,one_cpow,div_one,one_mul]
  rw [show (k:ℂ)^(-3+ix p.l) = SoftRetarded.dilation k p.l from rfl,
    show (k:ℂ)^(-(3/2:ℂ)+ix p.l) = softScale p k from rfl]
  by_cases m : pref p = 0
  · simp [m]
  field_simp
  linear_combination pref p * (P false (k*t)-P true (k*t)) * r

def ref (p : Model) (k t : ℝ) := Bulk.power (ix p.l) t / (t:ℂ)^4 * both p k t

def factor (p : Model) (k : ℝ) := (k:ℂ)^ix (-p.l) * SoftRetarded.scale k

include hp in
theorem weight (ht : t<0) (hk : 0<k) :
    ref p k t = factor p k * (k:ℂ) * ref p 1 (k*t) := by
  have m := ofReal_ne_zero.mpr hk.ne'
  have d : (k:ℂ)^ix (-p.l) * (k:ℂ)^ix p.l = 1 := by
    rw [← cpow_add _ _ m]
    simp [ix]
  have s : SoftRetarded.scale k * SoftRetarded.scale k = (k:ℂ)^3 := by
    rw [SoftRetarded.scale,← cpow_add _ _ m,← cpow_ofNat]
    congr 1
    norm_num
  rw [ref,ref,dilates hp ht hk,power_scaled hk ht,ofReal_mul,factor]
  change _ = _ * _ * (_ / _ * _)
  rw [show (k:ℂ)^ix (-p.l) * SoftRetarded.scale k * k *
      ((k:ℂ)^ix p.l * Bulk.power (ix p.l) t / ((k:ℂ) * t)^4 *
      (SoftRetarded.scale k * both p k t)) =
      ((k:ℂ)^ix (-p.l) * (k:ℂ)^ix p.l) * (SoftRetarded.scale k * SoftRetarded.scale k) *
      (k:ℂ) * (Bulk.power (ix p.l) t / ((k:ℂ)*t)^4 * both p k t) by ring,
    d,s]
  field_simp

include hp in
theorem scale_interval (ha : a<0) (hb : b<0) (hk : 0<k) :
    (∫ t in a..b, ref p k t) = factor p k * ∫ t in k*a..k*b, ref p 1 t := by
  have c : (∫ t in a..b, ref p k t) =
      ∫ t in a..b, factor p k * (k:ℂ) * ref p 1 (k*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact weight hp (lt_of_le_of_lt ht.2 (max_lt ha hb)) hk
  rw [c,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hk.ne',
    real_smul,ofReal_inv]
  field_simp [ofReal_ne_zero.mpr hk.ne']

def contact (p : Model) (c d : ℂ) (k : ℝ) := factor p k * (c + d * Real.log k)

theorem absent (p : Model) (c d : ℂ) : Tendsto (contact p c d) pos0 (𝓝 0) := by
  have a : Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) * ↑(Real.log k)) pos0 (𝓝 0) := by
    have t := (continuous_ofReal.tendsto 0).comp (tendsto_log_div_rpow_nhdsGT_zero
      (by norm_num : -(3/2:ℝ)<0))
    rw [ofReal_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    simp only [Function.comp_apply,Real.rpow_neg (mem_Ioi.mp hk).le,div_inv_eq_mul,ofReal_mul,mul_comm]
  have b := (vanish_power.mul_const c).add (a.mul_const d)
  simp only [zero_mul,zero_add] at b
  apply (vanishes (-p.l) b).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [contact,factor,SoftRetarded.scale,ofReal_cpow (mem_Ioi.mp hk).le]
  push_cast
  ring

theorem no_tone (p : Model) (c d : ℂ) (hv : v ≠ 0) :
    Tendsto (sample v (contact p c d)) pos0 (𝓝 0) := by
  apply identify (B := 0) hv
  simpa using absent p c d
end MWZ.ExchangeReference
