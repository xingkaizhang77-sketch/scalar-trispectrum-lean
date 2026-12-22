module
public import Clock.Branches

/-! Real time with an Abel regulator. The extension to complex decay
parameters is proved by differentiation under the integral and uniqueness. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def M (a z : ℂ) (x : ℝ) := (x:ℂ)^(a-1)*Complex.exp (-(z*x))
def ray (f : Wave) := ∫ x in Ioi (0:ℝ), f x

lemma Mcont (a z : ℂ) : ContinuousOn (M a z) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul _ (by fun_prop)
  exact continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl hx))

lemma Mint {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (M a z) (Ioi 0) := by
  have hi : IntegrableOn (fun x => x^(a.re-1)*Real.exp (-z.re*x)) (Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := a.re-1) (p := 1) (by linarith) one_pos hz
  apply hi.mono' ((Mcont _ _).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp [M,norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),Complex.norm_exp]

lemma succM (a z : ℂ) (x : ℝ) (hx : 0 < x) :
    M (a+1) z x = M a z x * x := by
  unfold M
  rw [show a+1-1 = a-1+1 by ring,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),cpow_one]
  ring

lemma laplace {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ray (M a z) = z^(-a)*Gamma a := by
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h : DifferentiableOn ℂ (fun w => ray (M a w)) U := by
    intro w hw
    change 0 < w.re at hw
    have ha' : 0 < (a+1).re := by simp; linarith
    let D := fun v => fun x => - M (a+1) v x
    have hv : {v : ℂ | w.re/2 < v.re} ∈ 𝓝 w :=
      continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hw))
    have meas : ∀ᶠ v in 𝓝 w, AEStronglyMeasurable (M a v) (volume.restrict (Ioi 0)) :=
      .of_forall fun _ => (Mcont _ _).aestronglyMeasurable measurableSet_Ioi
    have hb : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ v ∈ {v : ℂ | w.re/2 < v.re},
        ‖D v x‖ ≤ ‖M (a+1) (↑(w.re/2):ℂ) x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro v hv'
      change w.re/2 < v.re at hv'
      simp only [D,norm_neg,M,norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp
      nlinarith [mul_pos (sub_pos.mpr hv') (mem_Ioi.mp hx)]
    have hd : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ v ∈ {v : ℂ | w.re/2 < v.re},
        HasDerivAt (fun t => M a t x) (D v x) v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro v _
      apply ((((hasDerivAt_id' v).mul_const (x:ℂ)).neg.cexp).const_mul
        ((x:ℂ)^(a-1))).congr_deriv
      unfold D
      rw [succM _ _ _ hx]
      simp only [Pi.neg_apply,M]
      ring
    have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hv meas (Mint ha hw)
      ((Mint ha' hw).neg.aestronglyMeasurable) hb
      (Mint ha' (by simpa using half_pos hw : 0 < (↑(w.re/2):ℂ).re)).norm hd).2
    exact e.differentiableAt.differentiableWithinAt
  have g : DifferentiableOn ℂ (fun v => v^(-a)*Gamma a) U := by
    intro v hv
    exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (.inl hv))).mul_const
      (Gamma a)).differentiableWithinAt
  apply (h.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (g.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ) ∈ U by simp [U]) _ hz
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (mem_Ioi.mp hx).ne'
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := one_pos.trans hr
  unfold ray M
  rw [integral_cpow_mul_exp_neg_mul_Ioi ha hp,one_div,inv_cpow,cpow_neg]
  simp [arg_ofReal_of_nonneg hp.le,Real.pi_ne_zero.symm]
end Clock.InIn
