module
public import MWZ.PastRegions
/-! The complement of both open wedges is the late square together
with its unbounded diagonal. The latter vanishes identically. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Spectrum
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y : Bool) (v : ℝ)
  {e : ℝ}

def outside := (wedge true ∪ wedge false)ᶜ
lemma outside_meas : MeasurableSet outside := ((wedge_meas _).union (wedge_meas _)).compl

lemma gap_bound (he : 0<e) {t : Times 2} (ht : Tilt.neg t) (h : t ∈ outside) :
    ‖gap e t‖ ≤ 2*Real.exp 2 * ‖Tilt.switch 1 t‖ := by
  by_cases b : t 0=t 1
  · rw [equalTime _ _ b,norm_zero]
    positivity
  have a := ht 0
  have c := ht 1
  simp only [outside,mem_compl_iff,mem_union,wedge,ite_true,Bool.false_eq_true,ite_false,
    mem_ofPred_eq,max_lt_iff] at h
  have j : Tilt.length t ≤ 2 := by
    rw [Tilt.length,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg a,abs_of_neg c]
    rcases lt_or_gt_of_ne b with m|m
    · have := mt (fun l => Or.inl (And.intro (neg_lt_neg m) l)) h
      linarith
    have := mt (fun l => Or.inr (And.intro (neg_lt_neg m) l)) h
    linarith
  have g : 0≤Tilt.length t := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [simple_norm,Tilt.switch,Tilt.switch,norm_real,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc 2 (Real.exp 2),← Real.exp_add]
  have m : 1 ≤ Real.exp (2 + -(1*Tilt.length t)) := Real.one_le_exp_iff.mpr (by linarith)
  rw [two_mul (Real.exp _)]
  apply add_le_add _ _
  · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg he.le g))).trans m
  · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (norm_nonneg _)))).trans m

include hl eq in
theorem rest_zero :
    Tendsto (fun e => ∫ t in outside, mixedTest p k l q y v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 0) := by
  obtain ⟨R⟩ := available p
  have h : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have i : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have b := (Tilt.arm_degrees R (mag l) (mag l)).2
  have g := Tilt.abs_moment one_pos le_rfl (fun w => mix_reg w p k l hl q y) b
    (fun _ => Tilt.double R hl hl i h q v y)
  have c := (g.norm.const_mul (2*Real.exp 2)).restrict (s:=outside)
  suffices Tendsto (fun e => ∫ t in outside, mixedTest p k l q y v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 (∫ _ in outside, (0:ℂ) ∂Window.base Tilt.allTime 2)) by simpa
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ c ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    exact ((mixed_diff p (eq.symm ▸ hl) hl q y (v:=v) he.1 he.2.le).1).restrict.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem outside_meas,ae_restrict_of_ae (Tilt.support 2)] with t ht hneg
    rw [mixedTest,norm_mul,Tilt.signed,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gap_bound he hneg ht) (norm_nonneg _)
  refine .of_forall fun t => ?_
  have d : Continuous (fun e => mixedTest p k l q y v e t) := by
    unfold mixedTest gap simple Tilt.switch
    fun_prop
  simpa [ContinuousWithinAt,mixedTest,gap,simple,Tilt.switch] using
    (d.continuousWithinAt (s:=Ioi 0) (x:=0))

include hl eq in
theorem difference :
    Tendsto (mixedDiff p k l q y v) pos0 (𝓝 0) := by
  have h := ((region_zero p hl eq q y v true).add (region_zero p hl eq q y v false)).add
    (rest_zero p hl eq q y v)
  rw [zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  have g := (mixed_diff p (eq.symm ▸ hl) hl q y (v:=v) he.1 he.2.le).1
  have i : Disjoint (wedge true) (wedge false) := by
    rw [disjoint_left]
    simp only [wedge,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq,max_lt_iff]
    exact fun t a b => not_lt_of_ge a.1.le b.1
  rw [← setIntegral_union i (wedge_meas false) g.integrableOn g.integrableOn,
    outside,integral_add_compl ((wedge_meas true).union (wedge_meas false)) g]
  rfl
end MWZ.Past
