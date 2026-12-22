module
public import MWZ.CutRead
public import MWZ.CutKernel
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.Window.Split MWZ.Original.Bridge MWZ.Window
variable (P : Model) {k u ks : ℝ} (e r : ℝ)

def dataAt (ks k : ℝ) (q : Bool) :=
  if q then physicalData P e r ks k else turn (physicalData P e r ks k)

def rectangle (ks k u : ℝ) :=
  ∑ q : Bool, tensor (dataAt P e r ks k q) (dataAt P e r ks u (!q)) (decide (u < k))


lemma rectangle_eq (hk : 0 < k) (hu : 0 < u) (hs : 0 < ks) :
    rectangle P e r ks k u =
    ↑(hardScale k k * hardScale u u) *
      four (endpoint P true (-P.m)) (endpoint P true P.m) P.l P.m
        |Real.log ((u+u)/(k+k))| (AppendixA.mixedPower P.m (k+k) (u+u) ks) e r := by
  have h := add_pos hk hk
  have g := add_pos hu hu
  by_cases t : u < k
  · have n := Real.log_nonneg ((one_le_div g).mpr (add_le_add t.le t.le))
    have f : |Real.log ((u+u)/(k+k))| = Real.log ((k+k)/(u+u)) := by
      rw [← inv_div,Real.log_inv,abs_neg,abs_of_nonneg n]
    have z : AppendixA.mixedPower P.m (k+k) (u+u) ks =
        AppendixA.mixedPower P.m (u+u) (k+k) ks := mul_comm _ _
    have a (X Y : Data) : tensor Y X true = tensor X Y false := Window.Split.swap X Y false
    rw [f,z,mul_comm (hardScale k k),← glue_eq _ _ _ _ _ _ _ _ _ _ _ g h hs]
    simp only [rectangle,decide_eq_true t,Fintype.sum_bool,dataAt,ite_true,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_false,a,physical_side P e r hk hs,physical_side P e r hu hs,glue]
    exact add_comm _ _
  · have n := Real.log_nonneg ((one_le_div h).mpr (add_le_add (le_of_not_gt t) (le_of_not_gt t)))
    rw [abs_of_nonneg n,← glue_eq _ _ _ _ _ _ _ _ _ _ _ h g hs]
    simp only [rectangle,decide_eq_false t,Fintype.sum_bool,dataAt,ite_true,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_false,physical_side P e r hk hs,physical_side P e r hu hs,glue]

def tail (k u : ℝ) (j : ℕ) (h : ℝ) :=
  let A := normSq (BD.late P.m)
  let B := normSq (BD.late (-P.m))
  let L := |Real.log ((u+u)/(k+k))|
  let F := cis ((P.l-P.m)*L)*Ordered.orderedTail (endpoint P true (-P.m)) j A B h e r +
           cis ((P.l+P.m)*L)*Ordered.orderedTail (endpoint P true P.m) j B A h e r
  ↑(hardScale k k * hardScale u u) * (F + conj F)

def clockIntegral (ks k u : ℝ) (j : ℕ) (h : ℝ) : InIn.Reg := fun e r =>
  rectangle P e r ks k u + tail P e r k u j h

theorem integral_eq (hk : 0 < k) (hu : 0 < u) (hs : 0 < ks) (j : ℕ) :
    clockIntegral P ks k u j = projectedSignal P k k u u ks j := by
  funext h e r
  rw [clockIntegral,rectangle_eq P e r hk hu hs]
  dsimp only [projectedSignal,Ray.ordered]
  rw [mul_add]
  rfl

theorem clock_finite (hk : 0 < k) (hu : 0 < u) (hs : 0 < ks)
    (ha : P.α ≠ 0) (j : ℕ) :
    Ordered.EvaluatesOrdered (clockIntegral P ks k u j)
      (TeX.collapsedFinite P.α P.Λ P.c P.l P.m k k u u ks) := by
  rw [integral_eq P hk hu hs j]
  exact four_signals P j ha hk hk hu hu hs

theorem clock_large (hk : 0 < k) (hu : 0 < u) (hs : 0 < ks) (j : ℕ)
    (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l)
    (family : ℝ → Model)
    (h : ∀ n, 0 < n → (family n).α = α ∧ (family n).Λ = Λ ∧ (family n).c = c ∧
      (family n).l = n*l ∧ (family n).m = n*m) :
    ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → Ordered.EvaluatesOrdered
      (clockIntegral (family n) ks k u j) (A n : ℂ)) ∧
      Tendsto (fun n : ℝ => n*(A n -
      TeX.collapsedWave α Λ c (n*l) (n*m) (k+k) (u+u) (k*k*u*u))) atTop (𝓝 0) := by
  simp_rw [integral_eq _ hk hu hs j]
  exact leading j α Λ c l m ha hΛ hm hl family h hk hk hu hu hs
end MWZ.Ray
