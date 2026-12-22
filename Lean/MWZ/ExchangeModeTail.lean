module
public import MWZ.ExchangeAbelDE

/-! Tail estimates for a forced oscillator. Derivative control follows
from the equation and decay of the field via a unit interval estimate.
The primitive estimate follows the proof of Clock.BDModeReverse. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode

private lemma tail_primitive {f g : Wave} (d : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (h : Tendsto f atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
    (b : g =O[atTop] fun t : ℝ => (t^(n+1))⁻¹) :
    f =O[atTop] fun t : ℝ => (t^n)⁻¹ := by
  obtain ⟨C,_,hb⟩ := b.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.1 hb.bound
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : -(↑(n+1:ℕ):ℝ) < -1 := by push_cast;linarith
  apply IsBigO.of_bound (C/n)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop a] with t ht he
  have j := (integrableOn_Ioi_rpow_of_lt q ht).const_mul C
  have k : ∀ᵐ x ∂volume.restrict (Ioi t), ‖deriv f x‖ ≤ C*x^(-(↑(n+1:ℕ):ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp := ht.trans hx
    rw [(d x hp).deriv,Real.rpow_neg hp.le,Real.rpow_natCast]
    simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (x^(n+1))⁻¹)] using
      ha x (he.trans (mem_Ioi.mp hx).le)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto
    (d t ht).continuousAt.continuousWithinAt
    (fun x hx => (d x (ht.trans hx)).differentiableAt.hasDerivAt)
    (j.mono' (measurable_deriv f).aestronglyMeasurable k) h
  have bnd := norm_integral_le_of_norm_le j k
  rw [e,zero_sub,norm_neg,integral_const_mul,integral_Ioi_rpow_of_lt q ht,
    show -(↑(n+1:ℕ):ℝ)+1 = -n by push_cast;ring,
    Real.rpow_neg ht.le,Real.rpow_natCast] at bnd
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (t^n)⁻¹)]
  exact bnd.trans (le_of_eq (by ring))

def Decay (n : ℕ) (F : Wave) := F =O[atBot] fun t : ℝ => ((-t)^n)⁻¹

lemma tail_est {n : ℕ} {f g : Wave} (d : ∀ t : ℝ, t<0 → HasDerivAt f (g t) t)
    (h : Tendsto f atBot (𝓝 0)) (hn : 0<n) (b : Decay (n+1) g) : Decay n f := by
  have e (x : ℝ) (hx : 0<x) : HasDerivAt (fun t => f (-t)) (-g (-x)) x := by
    simpa [Function.comp_def] using! (d _ (neg_lt_zero.mpr hx)).scomp x (hasDerivAt_id' x).neg
  have a := tail_primitive e (h.comp tendsto_neg_atTop_atBot) hn
    (by simpa [Function.comp_def] using
      (b.neg_left.comp_tendsto tendsto_neg_atTop_atBot))
  unfold Decay
  simpa only [Function.comp_def,neg_neg] using a.comp_tendsto tendsto_neg_atBot_atTop

lemma slope_zero {F G H : Wave} (f : Tendsto F atBot (𝓝 0)) (h : Tendsto H atBot (𝓝 0))
    (u : ∀ t : ℝ, t<0 → HasDerivAt F (G t) t)
    (v : ∀ t : ℝ, t<0 → HasDerivAt G (H t) t) : Tendsto G atBot (𝓝 0) := by
  have a := tendsto_atBot_add_const_right atBot (1:ℝ) tendsto_id
  have i : Tendsto (fun x : ℝ => F (x+1)-F x-G x) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨z,hz⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h (ε/2) (half_pos hε))
    filter_upwards [a.eventually (eventually_le_atBot z),a.eventually (eventually_lt_atBot 0)] with x tx tx'
    have t : x+1<0 := tx'
    have c : x+1≤z := tx
    have b : IntervalIntegrable G volume x (x+1) :=
      (show ContinuousOn G (Iio 0) from fun _ hs => (v _ hs).continuousAt.continuousWithinAt).mono
        (negInterval (by linarith : x<0) t) |>.intervalIntegrable
    have w : ‖∫ s in x..x+1, G s - G x‖ ≤ ε/2*|(x+1)-x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le (le_add_of_nonneg_right zero_le_one)] at hs
      have d := (convex_Iic (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := H) (C:= ε/2)
        (fun y hy => (v y (lt_of_le_of_lt hy t)).hasDerivWithinAt)
        (fun y hy => by simpa only [dist_zero_right] using
          (hz y ((mem_Iic.mp hy).trans c)).le)
        (show x ∈ Iic (x+1) by simp) (show s ∈ Iic (x+1) from hs.2)
      rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs.1)] at d
      exact d.trans (mul_le_of_le_one_right (half_pos hε).le (by linarith [hs.2]))
    rw [intervalIntegral.integral_sub b intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => u y (negInterval (by linarith : x<0) t hy)) b,add_sub_cancel_left,
      one_smul,abs_one,mul_one] at w
    simpa only [dist_zero_right] using w.trans_lt (half_lt_self hε)
  simpa only [Function.comp_def,id_eq,sub_zero,sub_sub_cancel] using ((f.comp a).sub f).sub i

end MWZ.ExchangeMode
