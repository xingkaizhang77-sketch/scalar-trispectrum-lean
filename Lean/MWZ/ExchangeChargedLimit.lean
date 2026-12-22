module
public import MWZ.ExchangeChargedPrimitive
/-! Remove the actual switch before varying the hard momenta. We
state all limits in the source frequency, independently of the
polynomial degree of the two-light-leg source. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.Spectrum
variable {k D z w : ℂ} {U V : Wave} {x C : ℝ} {n : ℕ}
    {u v : ℝ → Wave} {j d : Wave}

lemma low_cap (g : Growth U (3/2) C) (hn : n≤1) (hz : z.re = -2) (hw : 0≤w.re)
    (hx : x≤ -1) :
    ‖entry n z w U x‖ ≤ C*((-x)^((-7/2):ℝ)) := by
  apply (g.pw_bound hx n 4 z w).trans
  apply mul_le_mul_of_nonneg_left _ g.pos
  apply (mul_le_of_le_one_right (Real.rpow_nonneg (neg_pos.mpr (neg hx)).le _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw (neg hx).le))).trans
  apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤ -x)
  have t : (n:ℝ) ≤ 1 := by exact_mod_cast hn
  norm_num [hz]
  linarith

variable (hx : x≤ -1) (hz : z.re = -2) (hn : n≤1)
include hx hz hn in
lemma base_limit (g : ∀ᶠ q in pos0, Growth (u q) (3/2) C)
    (hw : ∀ᶠ q in pos0, 0≤(j q).re) (wj : Tendsto j pos0 (𝓝 w))
    (hu : ∀ t : ℝ, t≤ -1 → Tendsto (fun q => u q t) pos0 (𝓝 (U t))) :
    Tendsto (fun q => past n z (j q) (u q) x) pos0 (𝓝 (past n z w U x)) := by
  have m := (power_tail (by norm_num : (-7/2:ℝ)< -1)).mono_set (Iic_subset_Iic.mpr hx)
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (m.const_mul C)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [entry,pw]
    exact (((((wj.mul_const (t:ℂ)).cexp).const_mul _).mul
      (hu t ((mem_Iic.mp ht).trans hx))).div_const _)
  · exact g.mono fun q e => ((cont_entry _ _ _ e.cont).mono
      (Iic_subset_Iio.mpr (neg hx))).aestronglyMeasurable measurableSet_Iic
  · filter_upwards [g,hw] with q e t
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy using
      low_cap e hn hz t ((mem_Iic.mp hy).trans hx)

include hx hz in
lemma value_limit (g : ∀ᶠ q in pos0, Growth (u q) (3/2) C)
    (hw : ∀ᶠ q in pos0, 0≤(j q).re) (wj : Tendsto j pos0 (𝓝 w))
    (hu : ∀ t : ℝ, t≤ -1 → Tendsto (fun q => u q t) pos0 (𝓝 (U t)))
    (hv : Tendsto (fun q => v q x) pos0 (𝓝 (V x)))
    (hd : Tendsto d pos0 (𝓝 k)) (hk : k^2+w^2≠0) (D : ℂ) (n : ℕ) :
    Tendsto (fun q => value (d q) D z (j q) (u q) (v q) x n) pos0
      (𝓝 (value k D z w U V x n)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact base_limit hx hz (by decide : 0≤1) g hw wj hu
  | one => exact base_limit hx hz (by decide : 1≤1) g hw wj hu
  | more n h l =>
    have f : Tendsto (fun q => flux n z (j q) (u q) (v q) x) pos0 (𝓝 (flux n z w U V x)) := by
      simp only [ExchangeAbel.flux,pw]
      exact ((((wj.mul_const _).cexp.const_mul _).mul (hv.sub
        ((((wj.mul_const _).const_add _).mul (hu x hx)).div_const _))).div_const _)
    simp only [value]
    exact ((f.neg.sub (h.const_mul _)).sub ((wj.const_mul 2 |>.mul_const _).mul l)).div
      ((hd.pow 2).add (wj.pow 2)) hk

end MWZ.ExchangeCharged
