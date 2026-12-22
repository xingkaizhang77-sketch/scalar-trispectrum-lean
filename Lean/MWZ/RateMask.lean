module
public import MWZ.RateBoxes
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Keep the current sign and sum over the mixing sign, for both choices of switch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v e : ℝ) (z : Bool)

def source (k l : Vec) (t : Times 2) :=
  switch z e t * Tilt.signedEnd v (Branch.block p k l q a₀ y) 0 t

include hl eq in
lemma source_int (he : 0<e) (he' : e≤1) :
    Integrable (source p q y a₀ v e z k l) space := by
  cases z
  · obtain ⟨R⟩ := Window.Late.available p
    have h : Window.Late.Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
    have i : Window.Late.Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
    exact Tilt.abs_moment he he' (Branch.regular p hl q a₀ y) (Tilt.arm_degrees R _ _).2
      (fun _ => Branch.double R hl hl i h q a₀ v y)
  exact pure p hl eq q y a₀ v (by positivity : 0 < (↑(2:ℕ):ℝ)*e)

lemma source_diff (k l : Vec) :
    source p q y a₀ v e false k l - source p q y a₀ v e true k l =
      Branch.mixedTest p k l q y a₀ v e := by
  funext t
  simp [source,switch,Branch.mixedTest,Past.gap,sub_mul]

lemma tilt_reg (w : Cutoffs) (h : Order.acceptable w G) : Order.acceptable w (tilt z e G) :=
  fun a => (show Continuous (fun t : Times n => switch z e t) by
    unfold switch simple Tilt.switch Tilt.length; split <;> fun_prop).continuousOn.mul (h a)

lemma expand (k l : Vec) (t : Times 2) :
    source p q y a₀ v e z k l t =
    ∑ a : Signs 2, Branch.mask a₀ (a 0) *
      (tilt z e (Split.mixed p k l q y) a t * Bulk.power (Δ v) (t 0)) := by
  simp only [source,Tilt.signedEnd,Branch.block,Finset.mul_sum,tilt]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

include hl in
theorem selected (k : Vec) :
    moment W e z (Split.mixed p k l q y) 0 a₀ v =
      inner W (source p q y a₀ v e z k l) false 0 := by
  have f := tilt_reg e z W (mix_reg W p k l hl q y)
  have b : test false 0 = univ := by ext; simp [test]
  rw [inner,b,indicator_univ]
  simp_rw [expand]
  rw [integral_finsetSum]
  swap
  · exact fun a _ => (on_box ((f a).mul (power_reg W v 0))).const_mul _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a 0 = a₀
  · simp [Branch.mask,h,Split.moment]
  simp [Branch.mask,h,Ne.symm h]
end MWZ.Rate
