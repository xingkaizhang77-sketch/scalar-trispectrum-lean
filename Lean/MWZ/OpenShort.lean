module
public import MWZ.OpenCut
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A uniform short-interval bound for one leg before any SK cancellation. The subtraction in the switching kernel supplies two powers of time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable {G : Weight 1} (u : ∀ a, Uniform (G a)) (v : ℝ) (a : Bool)

include u in
lemma capped :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0<t → t≤1 → ‖G ![a] ![-t]‖ ≤ C := by
  obtain ⟨C,d,h,f⟩ := u ![a]
  refine ⟨C * 2^d,by positivity,fun t ht h' => ?_⟩
  have y : (![-t] : Times 1) ∈ Span.region (-t) 1 := by intro i _; fin_cases i; exact le_rfl
  apply (f _ _ (neg_lt_zero.mpr ht) y).trans
  have k : Span.rad (![-t] : Times 1) ≤ 2 := by
    rw [Span.rad,lift1,abs_neg,abs_of_pos ht];linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Span.pos _).le k _) h

lemma point {C t e : ℝ} (he : 0<e) (ht : 0<t) (h : ‖G ![a] ![-t]‖ ≤ C) :
    ‖(-1/↑(-t:ℝ) : ℂ)^4 * (Spectrum.weighted e (raw G 0 v ![a]) ![-t] -
      raw G 0 v ![a] ![-t])‖ ≤ (e^2*C)*t^(-(1:ℝ)/2) := by
  simp only [Spectrum.weighted,lift1,abs_neg,abs_of_pos ht,
    show ∀ z y : ℂ, z*y-y = (z-1)*y by intros;ring,raw,norm_mul,norm_pow,
    norm_div,norm_neg,norm_one,norm_real,Matrix.cons_val_zero,Bulk.power,neg_neg,
    norm_cpow_eq_rpow_re_of_pos ht]
  norm_num [Δ,ix]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (missing_bound he ht)
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity) (by positivity)) (by positivity)).trans_eq
  have b : t^((3:ℝ)/2) = t^2*t^(-(1:ℝ)/2) := by
    rw [← Real.rpow_two t,← Real.rpow_add ht];norm_num
  rw [b]
  field_simp
  rw [abs_of_pos ht]

include u in
lemma short :
    ∃ C : ℝ, ∀ (W : Cutoffs), -1 ≤ W.a → W.a ≤ W.b → ∀ e : ℝ, 0<e →
    ‖∫ t, Spectrum.weighted e (raw G 0 v ![a]) t - raw G 0 v ![a] t
      ∂Window.base (window W) 1‖ ≤ e^2*C := by
  obtain ⟨C,hC,g⟩ := capped u a
  refine ⟨C * ∫ x in (0:ℝ)..1, x^(-(1:ℝ)/2), fun W ha h e he => ?_⟩
  rw [pi_one,window,Dyson.Chart.integral _ (show (Dyson.conformal W).lo ≤ (Dyson.conformal W).hi from h)]
  let f := fun t : ℝ => (-1/↑t:ℂ)^4 * (Spectrum.weighted e (raw G 0 v ![a]) ![t] - raw G 0 v ![a] ![t])
  change ‖∫ t in W.a..W.b, f t‖ ≤ _
  rw [← neg_neg W.a,← neg_neg W.b,← intervalIntegral.integral_comp_neg]
  have r := neg_le_neg h
  apply (intervalIntegral.norm_integral_le_of_norm_le r _
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -1/2)).const_mul (e^2*C))).trans
  · rw [intervalIntegral.integral_const_mul,← mul_assoc]
    have c : 0 ≤ e^2*C := mul_nonneg (sq_nonneg _) hC
    apply mul_le_mul_of_nonneg_left _ c
    apply intervalIntegral.integral_mono_interval (neg_pos.mpr W.hb).le r (by linarith)
      _ (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  refine .of_forall fun t ht => ?_
  have z := (neg_pos.mpr W.hb).trans ht.1
  exact point v a he z (g _ z (ht.2.trans (by linarith)))
end MWZ.OpenEnd
