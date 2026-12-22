module
public import MWZ.RateZone
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A single vanishing majorant for the partially integrated wedges. Absolute values are taken after integrating the earlier oscillatory time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

def mass (k l : Vec) (d : Bool) (e : ℝ) :=
  ∑ a : Bool, ∫ z in Ioi (0:ℝ), ‖Branch.path p q y a₀ v k l d a e z‖

lemma mass_pos (k l : Vec) (d : Bool) (e : ℝ) : 0 ≤ mass p q y a₀ v k l d e :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

include hl eq in
theorem mass_limit (d : Bool) : Tendsto (mass p q y a₀ v k l d) pos0 (𝓝 0) := by
  have j (a : Bool) : Tendsto (fun e => ∫ z in Ioi (0:ℝ), ‖Branch.path p q y a₀ v k l d a e z‖)
      pos0 (𝓝 0) := by
    let A := (earlier_bound p q y v hl eq d a).some
    have B := Branch.later_bound p hl eq q y a₀ v d a
    suffices Tendsto (fun e => ∫ z in Ioi (0:ℝ), ‖Branch.path p q y a₀ v k l d a e z‖)
        pos0 (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) by simpa
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (B.major.const_mul A.amount) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (A.late_int B he).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [norm_norm, Branch.path,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (A.uniform he (mem_Ioi.mp hz).le) (norm_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simpa only [Branch.path,zero_mul,norm_zero] using ((A.vanishes (mem_Ioi.mp hz).le).mul_const
      (Branch.selected p q k l y v a₀ (!d) a z)).norm
  have r := tendsto_finsetSum Finset.univ fun a _ => j a
  rw [Finset.sum_const_zero] at r
  exact r

include hl eq in
theorem region_le (b c : ℝ) (o d : Bool) (ho : d = true → o = false)
    {e : ℝ} (he : 0<e) (he' : e≤1) :
    ‖∫ t in wedge d, (domain b c o).indicator (Branch.mixedTest p k l q y a₀ v e) t ∂space‖ ≤
      mass p q y a₀ v k l d e := by
  rw [region p hl eq q y a₀ v b c o d ho he he']
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  let A := (earlier_bound p q y v hl eq d a).some
  have B := Branch.later_bound p hl eq q y a₀ v d a
  exact norm_integral_le_of_norm_le (A.late_int B he).norm
    (.of_forall fun _ => norm_indicator_le_norm_self _ _)
end MWZ.Rate
