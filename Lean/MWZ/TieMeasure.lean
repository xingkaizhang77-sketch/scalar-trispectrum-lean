module
public import MWZ.OpenRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Exact scaling on the whole past interval, including the conformal density. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

open scoped ENNReal
variable {b h : ℝ} (hh : 0<h) (hb : b<0) {n : ℕ}
include hh in
lemma past_map (b : ℝ) :
    (Span.past b).map (h * ·) = ENNReal.ofReal (h^3) • Span.past (h*b) := by
  let f := fun t : ℝ => ENNReal.ofReal (Dyson.scale t ^ 4)
  have m : Measurable f := by unfold f Dyson.scale;fun_prop
  have u : Measurable (fun x => h*x) := measurable_const.mul measurable_id
  have r : (volume.restrict (Iic b)).map (h * ·) =
      ENNReal.ofReal h⁻¹ • volume.restrict (Iic (h*b)) := by
    have z := Measure.restrict_map (μ:=volume) u (measurableSet_Iic (a:=h*b))
    rw [Real.map_volume_mul_left hh.ne',abs_of_pos (inv_pos.mpr hh), Measure.restrict_smul,
      show (fun x => h*x) ⁻¹' Iic (h*b) = Iic b by ext x;exact mul_le_mul_iff_right₀ hh] at z
    exact z.symm
  ext S hs
  rw [Span.past,Measure.map_apply u hs,withDensity_apply _ (u hs),smul_apply,
    Span.past,withDensity_apply _ hs]
  change (∫⁻ x in (h * ·) ⁻¹' S, f x ∂volume.restrict (Iic b)) =
    ENNReal.ofReal (h^3) * ∫⁻ x in S, f x ∂volume.restrict (Iic (h*b))
  have k (x : ℝ) : f x = ENNReal.ofReal (h^4) * f (h*x) := by
    unfold f Dyson.scale
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
    congr 2
    field_simp
  conv_lhs => arg 2; ext x; rw [k x]
  rw [lintegral_const_mul _ (show Measurable fun x => f (h*x) from m.comp u), ← lintegral_map m u]
  rw [← Measure.restrict_map u hs,r,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show h^4*h⁻¹ = h^3 by field_simp]


include hh hb in
lemma many (n : ℕ) :
    (Window.base (Span.past b) n).map (Mean.stretch h) =
      ENNReal.ofReal (h^(3*n)) • Window.base (Span.past (h*b)) n := by
  have := Span.total hb
  have := Span.total (mul_neg_of_pos_of_neg hh hb)
  have v : ∀ _ : Fin n, SigmaFinite ((Span.past b).map (h * ·)) := fun _ => inferInstance
  unfold Window.base Mean.stretch
  rw [Measure.pi_map_pi (μ:=fun _ : Fin n => Span.past b) (f:=fun _ => (h * ·))
    (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
  apply Measure.pi_eq
  intro S _
  rw [smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [past_map hh,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_mul,ENNReal.ofReal_pow (pow_nonneg hh.le 3),ENNReal.ofReal_pow hh.le]

include hh hb in
lemma scale (F : Times n → ℂ) :
    (∫ t, F t ∂Window.base (Span.past (h*b)) n) =
    (h:ℂ)⁻¹^(3*n) * ∫ t, F (Mean.stretch h t) ∂Window.base (Span.past b) n := by
  have k : MeasurableEmbedding (Mean.stretch (n:=n) h) :=
    (MeasurableEquiv.smul (α:=Times n) (Units.mk0 h hh.ne')).measurableEmbedding
  rw [← k.integral_map,many hh hb,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),real_smul,ofReal_pow,← mul_assoc,← mul_pow,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hh.ne'),one_pow,one_mul]


end MWZ.Tie

