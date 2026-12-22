module
public import MWZ.ShoreChart
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! After restoring the conformal measure the endpoint singularity is at worst an integrable inverse square root. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

def half (u : ℝ) := (-u)^(-(1/2:ℝ))
lemma half_pos' (u : ℝ) (h : u<0) : 0 ≤ half u := Real.rpow_nonneg (neg_pos.mpr h).le _
lemma half_int : IntegrableOn half (Ioo (-1:ℝ) 0) := by
  have k := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
  have g : IntervalIntegrable half volume (-1:ℝ) 0 := by simp only [zero_sub,neg_zero] at k;exact k
  exact ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (-1:ℝ)≤0)).mp g).mono_set Ioo_subset_Ico_self

lemma arith {u h C A : ℝ} (hu : u<0) (hh : 0<h) :
    ‖Strip.weightTime u‖ * (A * (C * (‖Trace.envelope (h*u)‖ * (h*u)^2) / ‖Strip.diameter h‖)) =
      A*C*h^2*half u := by
  have r := neg_pos.mpr hu
  have m : (-u)^(3/2:ℝ) = half u * (-u)^2 := by
    rw [half,← Real.rpow_natCast _ 2,← Real.rpow_add r]
    norm_num
  rw [Strip.weightTime,norm_pow,norm_div,norm_neg,norm_one,norm_real,Real.norm_of_nonpos hu.le,
    Trace.envelope,Bulk.power,← mul_neg,norm_cpow_eq_rpow_re_of_pos (mul_pos hh r),
    Strip.diameter,norm_cpow_eq_rpow_re_of_pos hh,Real.mul_rpow hh.le r.le]
  have k : (3/2:ℂ).re = 3/2 := by norm_num
  rw [k,m]
  have z := Real.rpow_pos_of_pos hh (3/2:ℝ)
  have y := hu.ne
  field_simp

set_option maxHeartbeats 800000 in
include hl eq ss st hd hd' in
lemma extra_bound :
    ∃ M : ℝ, 0≤M ∧ ∀ x : ℝ × ℝ, 0<x.1 → x.1≤1 → ∀ u ∈ Ico (-1:ℝ) 0,
      ‖extra p q hl eq s t δ x u‖ ≤ M*x.1^2*half u := by
  obtain ⟨A,a,g⟩ := FutureRate.later_bound p q ss st hd hd' ![true]
  obtain ⟨C,c,f⟩ := bound p hl eq q
  refine ⟨A*C,by positivity,fun x hh h u hu => ?_⟩
  have y : -1≤x.1*u := by nlinarith [mul_le_mul_of_nonneg_left hu.1 hh.le]
  have j := f (x.1*x.2) (x.1*u) y (mul_neg_of_pos_of_neg hh hu.2)
  simp only [extra,arc,Matrix.cons_val_zero,norm_mul,norm_div,Mean.unit p q hh,one_mul]
  rw [← arith hu.2 hh]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (g _ hu.2) (div_le_div_of_nonneg_right j (norm_nonneg _)) (by positivity) a)
    (norm_nonneg _)

include hl eq in
lemma extra_int (s t : Vec) (δ : ℝ) {x : ℝ × ℝ} (n : x.2<0) :
    AEStronglyMeasurable (extra p q hl eq s t δ x) (volume.restrict (Ioc (-1:ℝ) x.2)) := by
  have g := ((Strip.time_reg (u:=-1) n).mono Ioc_subset_Icc_self).aestronglyMeasurable
    (μ:=volume) measurableSet_Ioc
  have j := ((Strip.late_reg p q ![true] s t δ (by norm_num : (-1:ℝ)<0) n).mono
    Ioc_subset_Icc_self).aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have a := (wing_meas p q hl eq (x.1*x.2)).comp_measurable (show Measurable (fun u : ℝ => x.1*u) by fun_prop)
  unfold extra arc
  simp only [Matrix.cons_val_zero,div_eq_mul_inv]
  exact g.mul (j.mul (aestronglyMeasurable_const.mul
    (a.aestronglyMeasurable.mul aestronglyMeasurable_const)))
end MWZ.Shore
