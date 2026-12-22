module
public import MWZ.SectorFirst
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Initial switch comparison at a fixed current sign, with simultaneous cutoffs on both hard vertices and an optional restriction from the remote current. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

abbrev space := Window.base Tilt.allTime 2
def domain (b c : ℝ) (o : Bool) : Set (Times 2) :=
  {x | x 0 ≤ b ∧ x 1 ≤ b ∧ (o = true → c < x 0)}
def low (b c : ℝ) (o : Bool) : Set ℝ := {z | -z ≤ b ∧ (o = true → c < -z)}

lemma domain_ms (b c : ℝ) (o : Bool) : MeasurableSet (domain b c o) := by
  cases o <;> simp [domain] <;> measurability
lemma low_ms (b c : ℝ) (o : Bool) : MeasurableSet (low b c o) := by
  cases o <;> simp [low] <;> measurability

lemma restrict_pair (b c : ℝ) (o d : Bool) (ho : d = true → o = false)
    {t z : ℝ} (ht : z<t) :
    pair d t z ∈ domain b c o ↔ z ∈ low b c o := by
  have h : -z ≤ b → -t ≤ b := fun u => (neg_le_neg ht.le).trans u
  cases d
  · simp [domain,low,Past.pair]; tauto
  · specialize ho rfl
    simp [domain,low,Past.pair,ho]; tauto

include hl eq in
theorem region (b c : ℝ) (o d : Bool) (ho : d = true → o = false)
    {e : ℝ} (he : 0<e) (he' : e≤1) :
    (∫ t in wedge d, (domain b c o).indicator (Branch.mixedTest p k l q y a₀ v e) t ∂space) =
    ∑ a, ∫ z in Ioi (0:ℝ), (low b c o).indicator (Branch.path p q y a₀ v k l d a e) z := by
  have A (a : Bool) := (earlier_bound p q y v hl eq d a).some
  have B (a : Bool) := Branch.later_bound p hl eq q y a₀ v d a
  have g := (Branch.mixed_diff p (eq.symm ▸ hl) hl q y a₀ (v:=v) he he').1
  unfold Branch.path
  rw [ordered d (g.indicator (domain_ms b c o)),
    ← integral_finsetSum _ (fun a _ => ((A a).late_int (B a) he).indicator (low_ms b c o))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hd (t : ℝ) (ht : t ∈ Ioi (max z 1)) :=
    restrict_pair b c o d ho (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht))
  by_cases hx : z ∈ low b c o
  · have h (a : Bool) := ((A a).early_int he (mem_Ioi.mp hz).le).mul_const
      (Branch.selected p q k l y v a₀ (!d) a z)
    simp only [indicator_of_mem hx, earlier,← integral_mul_const]
    rw [← integral_finsetSum _ (fun a _ => h a)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [indicator_of_mem ((hd t ht).mpr hx)]
    exact Branch.pair_eq p q k l y v a₀ d hz
      (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht)) _
  · simp only [indicator_of_notMem hx, Finset.sum_const_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [indicator_of_notMem (mt (hd t ht).mp hx),mul_zero]
end MWZ.Rate
