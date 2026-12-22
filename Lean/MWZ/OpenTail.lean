module
public import MWZ.OpenPrimitive
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Absolute convergence at positive switch and the unswitched oscillatory value of one time-ordered tail. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past.Early
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
def tailValue (f : Wave) (e z : ℝ) := ∫ t in Ioi (max z 1), part e 0 t 0 * f t

variable {β e z : ℝ} {f : Wave} (A : Early β f)

lemma pcm (z e : ℝ) : AEStronglyMeasurable (A.pcorr e) (volume.restrict (Ioi (max z 1))) := by
  have p := A.meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_max_right z 1)) le_rfl)
  have h : AEStronglyMeasurable f (volume.restrict (Ioi (max z 1))) :=
    (show ContinuousOn f (Ioi (max z 1)) from fun t ht =>
      (A.deriv t ((le_max_right z 1).trans (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt).aestronglyMeasurable measurableSet_Ioi
  have u : Measurable (A.pU e) := by unfold pU part; fun_prop
  have v : Measurable (fun t => A.pV e t / (t:ℂ)^2) := by unfold pV part;fun_prop
  unfold pcorr; simp only [← div_mul_eq_mul_div (A.pV e _)]
  exact (u.aestronglyMeasurable.mul p).sub (v.aestronglyMeasurable.mul h)

lemma pcorr_int (he : 0≤e) :
    IntegrableOn (A.pcorr e) (Ioi (max z 1)) := by
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost).mono' (A.pcm z e)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact A.pcorr_le he ((le_max_right _ _).trans (mem_Ioi.mp ht).le)

include A in
lemma pearly_int (he : 0<e) :
    IntegrableOn (fun t => part e 0 t 0 * f t) (Ioi (max z 1)) := by
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul (12/e^2*A.C)).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((show Continuous (fun t => part e 0 t 0) by unfold part; fun_prop)).continuousOn.mul (fun t ht =>
      (A.deriv _ ((le_max_right z 1).trans (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := (le_max_right z 1).trans (mem_Ioi.mp ht).le
  exact A.scale h (exp_tail he (by linarith) (by decide))

lemma pidentity (he : 0<e) :
    tailValue f e z = -A.pprimitive e (max z 1) - ∫ t in Ioi (max z 1), A.pcorr e t := by
  have h := A.pearly_int (z:=z) he
  have v := A.pcorr_int (z:=z) he.le
  have w := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => A.pdifferentiate e ((le_max_right _ _).trans (mem_Ici.mp hx))) (h.add v) (A.phigh he)
  rw [integral_add h v,zero_sub] at w
  exact eq_sub_of_add_eq w

def tailLimit (z : ℝ) := -A.pprimitive 0 (max z 1) - ∫ t in Ioi (max z 1), A.pcorr 0 t

theorem converges (z : ℝ) : Tendsto (fun e => tailValue f e z) pos0 (𝓝 (A.tailLimit z)) := by
  have h (t : ℝ) : Continuous (fun e => A.pcorr e t) := by unfold pcorr pU pV part;fun_prop
  have q : Tendsto (fun e => ∫ t in Ioi (max z 1), A.pcorr e t) pos0
      (𝓝 (∫ t in Ioi (max z 1), A.pcorr 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun e => A.pcm z e) ?_ ((integrableOn_Ioi_rpow_of_lt
        (by linarith [A.order] : β-2 < -1) (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact A.pcorr_le (mem_Ioi.mp he).le ((le_max_right _ _).trans (mem_Ioi.mp ht).le)
    · exact .of_forall fun t => (h t).continuousWithinAt
  have b : Continuous (fun e => -A.pprimitive e (max z 1)) := by unfold pprimitive pU part;fun_prop
  have g := (show Tendsto _ pos0 _ from b.continuousWithinAt).sub q
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (A.pidentity (mem_Ioi.mp he)).symm

def maxCost := 4*A.M*A.C + A.cost/(1-β)
theorem pbound (he : 0<e) (z : ℝ) :
    ‖tailValue f e z‖ ≤ A.maxCost * (max z 1) * (max z 1)^(β-1) := by
  have k := le_max_right z (1:ℝ)
  have h := zero_lt_one.trans_le k
  rw [A.pidentity he,maxCost,add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  refine add_le_add ?_ ?_
  · rw [pprimitive,norm_mul,mul_assoc _ (max z 1),mul_comm (max z 1),← Real.rpow_add_one h.ne',
      sub_add_cancel,mul_assoc (4*A.M)]
    exact mul_le_mul (A.pU_bound k (exp_bound he.le h.le (by decide)) (exp_bound he.le h.le (by decide)))
      (A.bound _ k) (norm_nonneg _) (by have := A.Mpos; positivity)
  have C : 0 ≤ A.cost := by unfold cost N M; have := A.c; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (div_nonneg C (sub_nonneg.mpr A.order.le)) k) (by positivity))
  have a := (integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost
  apply (norm_integral_le_of_norm_le a ?_).trans
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith [A.order])
      (lt_max_of_lt_right one_pos),show β-2+1=β-1 by ring,show 1-β=-(β-1) by ring,div_neg]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact A.pcorr_le he.le ((le_max_right _ _).trans (mem_Ioi.mp ht).le)
end MWZ.Past.Early

