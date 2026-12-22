module
public import MWZ.RateNorm
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! On the remaining region use a small part of the damping at the remote vertex. The rate d is independent of the common switch e. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

def cap (d : ℝ) (x : Times 2) := Real.exp d * Real.exp (-(d*‖x‖))
def capped (k l : Vec) (d e : ℝ) (x : Times 2) :=
  cap d x * ‖Branch.mixedTest p k l q y a₀ v e x‖

include hl eq in
lemma pure {d : ℝ} (hd : 0<d) :
    Integrable (fun t => simple d ‖t‖ * Tilt.signedEnd v (Branch.block p k l q a₀ y) 0 t)
    space := by
  obtain ⟨R⟩ := Window.Late.available p
  have h : Window.Late.Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have i : Window.Late.Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  exact pure_int (Branch.regular p hl q a₀ y) (Tilt.arm_degrees R _ _).2
    (fun _ => Branch.double R hl hl i h q a₀ v y) d hd

lemma gap_two {e : ℝ} (he : 0≤e) (x : Times 2) : ‖gap e x‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [simple_norm,Tilt.switch,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have u : 0 ≤ Tilt.length x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have a := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg he u))
  have b := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg
    (show (0:ℝ) ≤ 2 by norm_num) he) (norm_nonneg x)))
  linarith

lemma cap_bound (k l : Vec) (d : ℝ) (t : Times 2) {e : ℝ} (he : 0≤e) :
    ‖capped p q y a₀ v k l d e t‖ ≤ Real.exp d * 2 *
    ‖simple d ‖t‖ * Tilt.signedEnd v (Branch.block p k l q a₀ y) 0 t‖ := by
  rw [capped,Real.norm_of_nonneg (by unfold cap; positivity),cap, Branch.mixedTest,norm_mul,
    norm_mul,simple_norm]
  calc
    _ ≤ Real.exp d * Real.exp (-(d*‖t‖)) *
        (2 * ‖Tilt.signedEnd v (Branch.block p k l q a₀ y) 0 t‖) := by
        gcongr; exact gap_two he _
    _ = _ := by ring

include hl eq in
theorem cap_int {d e : ℝ} (hd : 0<d) (he : 0<e) (he' : e≤1) :
    Integrable (capped p q y a₀ v k l d e) space := by
  have g := (Branch.mixed_diff p (eq.symm ▸ hl) hl q y a₀ (v:=v) he he').1
  apply ((pure p hl eq q y a₀ v hd).norm.const_mul (Real.exp d * 2)).mono'
  · exact (show Continuous (cap d) by unfold cap; fun_prop).aestronglyMeasurable.mul
      g.norm.aestronglyMeasurable
  refine .of_forall fun t => ?_
  exact cap_bound p q y a₀ v k l d t he.le

include hl eq in
theorem cap_limit {d : ℝ} (hd : 0<d) :
    Tendsto (fun e => ∫ t, capped p q y a₀ v k l d e t ∂space) pos0 (𝓝 0) := by
  suffices Tendsto (fun e => ∫ t, capped p q y a₀ v k l d e t ∂space)
      pos0 (𝓝 (∫ _ , (0:ℝ) ∂space)) by simpa
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((pure p hl eq q y a₀ v hd).norm.const_mul (Real.exp d * 2)) ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    exact (cap_int p hl eq q y a₀ v hd he.1 he.2.le).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine .of_forall fun t => ?_
    exact cap_bound p q y a₀ v k l d t (mem_Ioi.mp he).le
  refine .of_forall fun t => ?_
  have j : Continuous (fun e => capped p q y a₀ v k l d e t) := by
    unfold capped Branch.mixedTest gap simple Tilt.switch; fun_prop
  simpa [ContinuousWithinAt,capped,Branch.mixedTest,gap,simple,Tilt.switch] using
    (j.continuousWithinAt (s:=Ioi 0) (x:=0))
end MWZ.Rate
