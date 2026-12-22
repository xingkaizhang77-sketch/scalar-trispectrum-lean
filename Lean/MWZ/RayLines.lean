module
public import MWZ.RayDCT
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Assign budgets to both ends of every unexpanded heavy line. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {u : Cutoffs} {θ φ m A : ℝ} (h : Allowed θ φ) (hm : m≠0) (hA : 0≤A)
   (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A)
   (a b c d : Bool) {s k r : ℝ} (hs : 0<s) (hk : 0<k) (hr : 0<r) (F G J K : SourceFn)
local notation "g" => curve u θ φ
include h hm hA P hs
lemma est2 {x y : ℝ} (hx : x ∈ Icc u.a u.b) (hy : y ∈ Icc u.a u.b) :
    ‖twoBody g a b s m F G x y‖ ≤
    weight g a F (budget u.b θ A s) x * weight g b G (budget u.b θ A s) y := by
  simp only [twoBody,norm_mul,weight]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (line_bound h hm hA hs (P hs) a b hx hy) (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)

include hr
lemma est3 (t : Times 3) (ht : t∈box u 3) :
    ‖threeBody g a b c s m r F G K t‖ ≤
    weight g a F (budget u.b θ A s) (t 0) *
    weight g b G (fun z => budget u.b θ A s z * budget u.b θ A r z) (t 1) *
    weight g c K (budget u.b θ A r) (t 2) := by
  rw [threeBody,norm_mul,norm_mul]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (est2 h hm hA P b c hr G K (ht 1 (mem_univ _)) (ht 2 (mem_univ _))) (norm_nonneg _))
    (line_bound h hm hA hs (P hs) a b (ht 0 (mem_univ _)) (ht 1 (mem_univ _))) (norm_nonneg _) (by unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg))
  simp only [weight]
  exact le_of_eq (by ring)

include hk
lemma est4 (t : Times 4) (ht : t∈box u 4) :
    ‖fourBody g a b c d s m k r F G J K t‖ ≤
    weight g a F (fun z => budget u.b θ A s z * budget u.b θ A k z) (t 0) *
    weight g b G (fun z => budget u.b θ A s z * budget u.b θ A r z) (t 1) *
    weight g c J (budget u.b θ A k) (t 2) * weight g d K (budget u.b θ A r) (t 3) := by
  rw [fourBody,norm_mul,norm_mul]
  apply le_trans (mul_le_mul (mul_le_mul (est2 h hm hA P a c hk F J (ht 0 (mem_univ _)) (ht 2 (mem_univ _)))
    (est2 h hm hA P b d hr G K (ht 1 (mem_univ _)) (ht 3 (mem_univ _))) (norm_nonneg _) (by unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg))
    (line_bound h hm hA hs (P hs) a b (ht 0 (mem_univ _)) (ht 1 (mem_univ _))) (norm_nonneg _) (by unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg))
  simp only [weight]
  exact le_of_eq (by ring)
end MWZ.Pure
