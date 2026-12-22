module
public import MWZ.SpectrumAverage
/-! Exact measure cost when the closing surface moves. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Span
variable {x : ℝ} (hx : 0<x)

include hx in
lemma single :
    (∫ _t, (1:ℝ) ∂past (-x)) = (x^3)⁻¹ / 3 := by
  rw [past,integral_withDensity_eq_integral_toReal_smul (by unfold Dyson.scale;fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have m (t : ℝ) (ht : t ∈ Iic (-x)) :
      (ENNReal.ofReal (Dyson.scale t^4)).toReal • (1:ℝ) = (-t)^(-(4:ℝ)) := by
    have u : 0 < -t := hx.trans_le (le_neg.mp ht)
    rw [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (by positivity),Real.rpow_neg u.le,Real.rpow_ofNat,
      Dyson.scale,show -1/t = (-t)⁻¹ by ring,inv_pow]
  rw [setIntegral_congr_fun measurableSet_Iic m,
    integral_comp_neg_Iic (-x) (fun t : ℝ => t^(-(4:ℝ))),neg_neg,
    integral_Ioi_rpow_of_lt (by norm_num) hx,show -(4:ℝ)+1 = -3 by norm_num, Real.rpow_neg hx.le,
    Real.rpow_ofNat]
  ring

include hx in
lemma mass (n : ℕ) (C : ℝ) :
    (∫ _t, C*x^(3*n+1) ∂Window.base (past (-x)) n) = (C/3^n)*x := by
  have := total (neg_lt_zero.mpr hx)
  have v := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => past (-x))
    (fun _ : Fin n => fun _ : ℝ => (1:ℝ))
  simp only [Finset.prod_const_one,single hx,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at v
  have a := integral_const_mul (μ := Window.base (past (-x)) n) (C*x^(3*n+1))
    (fun _ => (1:ℝ))
  simp only [mul_one] at a
  rw [a]
  unfold Window.base
  rw [v,pow_succ,pow_mul,div_pow,inv_pow]
  field_simp
end MWZ.Spectrum
