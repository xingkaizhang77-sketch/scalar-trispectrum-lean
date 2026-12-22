module
public import MWZ.PastLater
/-! Apply the oscillatory estimate to each of the two strict
time orderings. Both choices of mixing are included. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Spectrum
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y : Bool) (v : ℝ)
  {e : ℝ}

def path (k l : Vec) (b a : Bool) (e z : ℝ) :=
  earlier (first p k l q y v b a) e z * second p k l q y v (!b) a z

include eq hl in
lemma region (he : 0<e) (he' : e≤1) (b : Bool) :
    (∫ t in wedge b, mixedTest p k l q y v e t ∂Window.base Tilt.allTime 2) =
    ∑ a, ∫ z in Ioi (0:ℝ), path p q y v k l b a e z := by
  have A (a : Bool) := (earlier_bound p q y v hl eq b a).some
  have B (a : Bool) := later_bound p hl eq q y v b a
  unfold path; rw [ordered b (mixed_diff p (eq.symm ▸ hl) hl q y he he').1,
    ← integral_finsetSum _ (fun a _ => (A a).late_int (B a) he)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have h (a : Bool) := ((A a).early_int he (mem_Ioi.mp hz).le).mul_const (second p k l q y v (!b) a z)
  simp only [earlier,← integral_mul_const]
  rw [← integral_finsetSum _ (fun a _ => h a)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    pair_eq p k l q y v b hz (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht)) _

include eq hl in
theorem region_zero (b : Bool) :
    Tendsto (fun e => ∫ t in wedge b, mixedTest p k l q y v e t ∂Window.base Tilt.allTime 2)
      pos0 (𝓝 0) := by
  have A (a : Bool) := (earlier_bound p q y v hl eq b a).some
  have B (a : Bool) := later_bound p hl eq q y v b a
  have t := tendsto_finsetSum Finset.univ fun a _ => (A a).ordered_limit (B a)
  rw [Finset.sum_const_zero] at t
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact (region p hl eq q y v he.1 he.2.le b).symm
end MWZ.Past
