module
public import MWZ.PastBounds
/-! Integrate the earlier time first and control the result uniformly
in the later time. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Spectrum
def earlier (f : Wave) (e z : ℝ) := ∫ t in Ioi (max z 1), D e z t 0 * f t
namespace Early
variable {β e z : ℝ} {f : Wave} (A : Early β f)

lemma cm (z e : ℝ) : AEStronglyMeasurable (A.corr e z) (volume.restrict (Ioi (max z 1))) := by
  have p := A.meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_max_right z 1)) le_rfl)
  have h : AEStronglyMeasurable f (volume.restrict (Ioi (max z 1))) :=
    (show ContinuousOn f (Ioi (max z 1)) from fun t ht =>
      (A.deriv t ((le_max_right z 1).trans (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt).aestronglyMeasurable measurableSet_Ioi
  have u : Measurable (A.U e z) := by unfold U D part; fun_prop
  have v : Measurable (fun t => A.V e z t / (t:ℂ)^2) := by unfold V D part;fun_prop
  unfold corr; simp only [← div_mul_eq_mul_div (A.V e z _)]
  exact (u.aestronglyMeasurable.mul p).sub (v.aestronglyMeasurable.mul h)

lemma corr_int (he : 0≤e) (hz : 0≤z) :
    IntegrableOn (A.corr e z) (Ioi (max z 1)) := by
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost).mono' (A.cm z e)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact A.corr_le he hz ((le_max_right _ _).trans (mem_Ioi.mp ht).le)

include A in
lemma early_int (he : 0<e) (hz : 0≤z) :
    IntegrableOn (fun t => D e z t 0 * f t) (Ioi (max z 1)) := by
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul (12/e^2*A.C)).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact (cont_t e z 0).continuousOn.mul (fun t ht =>
      (A.deriv _ ((le_max_right z 1).trans (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := (le_max_right z 1).trans (mem_Ioi.mp ht).le
  exact A.scale h (tail he hz (by linarith) (by decide))

lemma identity (he : 0<e) (hz : 0≤z) :
    earlier f e z = -A.primitive e z (max z 1) - ∫ t in Ioi (max z 1), A.corr e z t := by
  have h := A.early_int he hz
  have v := A.corr_int he.le hz
  have w := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => A.differentiate e z ((le_max_right _ _).trans (mem_Ici.mp hx))) (h.add v) (A.high he hz)
  rw [integral_add h v,zero_sub] at w
  exact eq_sub_of_add_eq w

include A in
theorem vanishes (hz : 0≤z) : Tendsto (fun e => earlier f e z) pos0 (𝓝 0) := by
  have h (t : ℝ) : Continuous (fun e => A.corr e z t) := by unfold corr U V D part;fun_prop
  have q : Tendsto (fun e => ∫ t in Ioi (max z 1), A.corr e z t) pos0
      (𝓝 (∫ t in Ioi (max z 1), A.corr 0 z t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun e => A.cm z e) ?_ ((integrableOn_Ioi_rpow_of_lt
        (by linarith [A.order] : β-2 < -1) (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact A.corr_le (mem_Ioi.mp he).le hz ((le_max_right _ _).trans (mem_Ioi.mp ht).le)
    · exact .of_forall fun t => (h t).continuousWithinAt
  have b : Continuous (fun e => -A.primitive e z (max z 1)) := by unfold primitive U D part;fun_prop
  have g := (show Tendsto _ pos0 _ from b.continuousWithinAt).sub q
  have i : -A.primitive 0 z (max z 1) - (∫ t in Ioi (max z 1), A.corr 0 z t) = 0 := by
    simp [primitive,corr,U,V,at_zero]
  rw [i] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (A.identity he hz).symm

def amount := (4*A.M*A.C + (4/‖A.d‖^2)*A.C) + A.cost/(1-β)
theorem uniform (he : 0<e) (hz : 0≤z) : ‖earlier f e z‖ ≤ A.amount * (max z 1)^(β-1) := by
  rw [A.identity he hz,amount,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add (A.low he.le hz)
  have a := (integrableOn_Ioi_rpow_of_lt (by linarith [A.order] : β-2 < -1)
    (lt_max_of_lt_right one_pos : 0 < max z 1)).const_mul A.cost
  apply (norm_integral_le_of_norm_le a ?_).trans
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith [A.order])
      (lt_max_of_lt_right one_pos),show β-2+1=β-1 by ring,show 1-β=-(β-1) by ring,div_neg]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact A.corr_le he.le hz ((le_max_right _ _).trans (mem_Ioi.mp ht).le)
end Early
end MWZ.Past
