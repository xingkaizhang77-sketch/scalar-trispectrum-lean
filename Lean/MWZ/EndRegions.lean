module
public import MWZ.EndLater
/-! The later vertex has to be summed before bounding the integrand
at zero. This step includes the non-derivative mixing. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
open MWZ.Spectrum
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
  {e : ℝ}

def path (k l : Vec) (b a : Bool) (e z : ℝ) :=
  earlier (Past.first p k l q y v b a) e z * selected p q k l y v a₀ (!b) a z

include eq hl in
lemma region (he : 0<e) (he' : e≤1) (b : Bool) :
    (∫ t in wedge b, mixedTest p k l q y a₀ v e t ∂Window.base Tilt.allTime 2) =
    ∑ a, ∫ z in Ioi (0:ℝ), path p q y a₀ v k l b a e z := by
  have A (a : Bool) := (earlier_bound p q y v hl eq b a).some
  have B (a : Bool) := later_bound p hl eq q y a₀ v b a
  unfold path; rw [ordered b (mixed_diff p (eq.symm ▸ hl) hl q y a₀ he he').1,
    ← integral_finsetSum _ (fun a _ => (A a).late_int (B a) he)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have h (a : Bool) := ((A a).early_int he (mem_Ioi.mp hz).le).mul_const (selected p q k l y v a₀ (!b) a z)
  simp only [earlier,← integral_mul_const]
  rw [← integral_finsetSum _ (fun a _ => h a)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    Branch.pair_eq p q k l y v a₀ b hz (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht)) _

include eq hl in
theorem region_zero (b : Bool) :
    Tendsto (fun e => ∫ t in wedge b, mixedTest p k l q y a₀ v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 0) := by
  have A (a : Bool) := (earlier_bound p q y v hl eq b a).some
  have B (a : Bool) := later_bound p hl eq q y a₀ v b a
  have t := tendsto_finsetSum Finset.univ fun a _ => (A a).ordered_limit (B a)
  rw [Finset.sum_const_zero] at t
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact (region p hl eq q y a₀ v he.1 he.2.le b).symm
include hl eq in
theorem rest_zero :
    Tendsto (fun e => ∫ t in outside, mixedTest p k l q y a₀ v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 0) := by
  obtain ⟨R⟩ := available p
  have h : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have i : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have b := (Tilt.arm_degrees R (mag l) (mag l)).2
  have g := Tilt.abs_moment one_pos le_rfl (regular p (k:=k) hl q a₀ y) b
    (fun _ => double R hl hl i h q a₀ v y)
  have c := (g.norm.const_mul (2*Real.exp 2)).restrict (s:=outside)
  suffices Tendsto (fun e => ∫ t in outside, mixedTest p k l q y a₀ v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 (∫ _ in outside, (0:ℂ) ∂Window.base Tilt.allTime 2)) by simpa
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ c ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    exact ((mixed_diff p (eq.symm ▸ hl) hl q y a₀ (v:=v) he.1 he.2.le).1).restrict.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem outside_meas,ae_restrict_of_ae (Tilt.support 2)] with t ht hneg
    rw [mixedTest,norm_mul,Tilt.signed,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gap_bound he hneg ht) (norm_nonneg _)
  refine .of_forall fun t => ?_
  have d : Continuous (fun e => mixedTest p k l q y a₀ v e t) := by
    unfold mixedTest gap simple Tilt.switch
    fun_prop
  simpa [ContinuousWithinAt,mixedTest,gap,simple,Tilt.switch] using
    (d.continuousWithinAt (s:=Ioi 0) (x:=0))

include hl eq in
theorem difference :
    Tendsto (mixedDiff p k l q y a₀ v) pos0 (𝓝 0) := by
  have h := ((region_zero p hl eq q y a₀ v true).add (region_zero p hl eq q y a₀ v false)).add
    (rest_zero p hl eq q y a₀ v)
  rw [zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  have g := (mixed_diff p (eq.symm ▸ hl) hl q y a₀ (v:=v) he.1 he.2.le).1
  have i : Disjoint (wedge true) (wedge false) := by
    rw [disjoint_left]
    simp only [Past.wedge,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq,max_lt_iff]
    exact fun t a b => not_lt_of_ge a.1.le b.1
  rw [← setIntegral_union i (wedge_meas false) g.integrableOn g.integrableOn,
    Past.outside,integral_add_compl ((wedge_meas true).union (wedge_meas false)) g]
  rfl
end MWZ.Branch
