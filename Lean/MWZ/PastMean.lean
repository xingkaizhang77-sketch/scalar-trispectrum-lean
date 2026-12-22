module
public import MWZ.TiltWave
/-! If (d/dt)(t f(1/t)) tends to z, f has the same limit at zero.
We work over the complex numbers without a scalar l'Hopital assumption. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Spectrum

theorem slope {f g : ℝ → ℂ} (v : ∀ t, 0<t → HasDerivAt f (g t) t)
    (u : Tendsto g atTop (𝓝 0)) : Tendsto (fun t => f t / (t:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨M,h⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp u (e/2) (by positivity)))
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (2*‖f M‖/e)] with t ht hy
  have a := (h M le_rfl).1
  have b := a.trans_le ht
  have k := (convex_Ici M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (v x (h x hx).1).hasDerivWithinAt)
    (fun x hx => (by simpa only [dist_zero_right] using (h x hx).2.le : ‖g x‖ ≤ e/2))
    (mem_Ici.mpr (le_refl M)) (mem_Ici.mpr ht)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht)] at k
  rw [dist_zero_right,norm_div,norm_real,Real.norm_of_nonneg b.le,div_lt_iff₀ b]
  have i := (div_lt_iff₀ he).mp hy
  have d := norm_add_le (f t-f M) (f M)
  rw [sub_add_cancel] at d
  nlinarith [mul_pos a he]

theorem unweight {F G : ℝ → ℂ} {z : ℂ}
    (v : ∀ t : ℝ, 0<t → HasDerivAt (fun t : ℝ => t * F t⁻¹) (G t⁻¹) t)
    (u : Tendsto G pos0 (𝓝 z)) : Tendsto F pos0 (𝓝 z) := by
  have h := slope (g := fun t => G t⁻¹-z) (fun t ht =>
    (v t ht).sub ((dreal t).mul_const z) |>.congr_deriv (by rw [one_mul]))
      (by simpa using (u.comp tendsto_inv_atTop_nhdsGT_zero).sub_const z)
  have w := (h.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).add_const z
  rw [zero_add] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,Pi.sub_apply,inv_inv,ofReal_inv]
  have k := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  field_simp
  ring
end MWZ.Past
