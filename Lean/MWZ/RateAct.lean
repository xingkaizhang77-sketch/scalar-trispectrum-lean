module
public import MWZ.RateMask
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Apply the two opposite powers of the commutator with the current restricted to be later than the remote vertex. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v e : ℝ) (z : Bool)

def coeff (u : Bool) := MWZ.sign a₀ * (-deltaWeight p.m 1 u u)

lemma kernel (a : Signs 2) {t : Times 2} {c : ℝ} (ht : t 0 < 0) (hc : c < 0) (x : ℂ) :
    x * Order.kernel p.m (a 0) (t 0) a₀ c =
    ∑ u : Bool, coeff p a₀ u * Bulk.power (Δ (index p.m (!u))) c *
      (test true c).indicator (fun r => (Branch.mask a₀ (a 0) *
        (x * Bulk.power (Δ (index p.m u)) (r 0)))) t := by
  by_cases h : a 0 = a₀
  · by_cases m : c < t 0
    · simp only [Order.kernel,h,m,and_self,ite_true,Order.jump_eq p ht hc,Order.basis,
        ← Flux.index_not,Finset.mul_sum,Branch.mask,coeff,indicator,
        test,mem_ofPred_eq,true_implies]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    simp [Order.kernel,h,m,test,indicator]
  simp [Order.kernel,h,Branch.mask,Ne.symm h,indicator]

include hl in
lemma act (k : Vec) {c : ℝ} (hc : c<0) :
    Order.act W p.m (tilt z e (Split.mixed p k l q y)) 0 a₀ c =
      ∑ u : Bool, coeff p a₀ u * Bulk.power (Δ (index p.m (!u))) c *
      inner W (source p q y a₀ (index p.m u) e z k l) true c := by
  let A := tilt z e (Split.mixed p k l q y)
  let T := fun a : Signs 2 => fun u : Bool => (test true c).indicator
    (fun t => Branch.mask a₀ (a 0) * (A a t * Bulk.power (Δ (index p.m u)) (t 0)))
  let V := fun u => coeff p a₀ u * Bulk.power (Δ (index p.m (!u))) c
  have i (a : Signs 2) (u : Bool) : Integrable (T a u) (base (window W) 2) := by
    have f := tilt_reg e z W (mix_reg W p k l hl q y)
    exact ((on_box ((f a).mul (power_reg W (index p.m u) 0))).const_mul _).indicator (test_ms _ _)
  trans ∑ a : Signs 2, ∑ u : Bool, V u * ∫ t, T a u t ∂base (window W) 2
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun u _ => (i a u).const_mul (V u))]
    refine integral_congr_ae ?_
    filter_upwards [box_mem W] with t ht
    exact kernel p a₀ a ((ht 0 (mem_univ _)).2.trans_lt W.hb) hc (A a t)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun a _ => i a u),inner]
  apply congrArg (V u * ·)
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases h : t ∈ test true c
  · simp only [T,indicator_of_mem h,expand,A]
  simp only [T,indicator_of_notMem h,Finset.sum_const_zero]
end MWZ.Rate
