module
public import MWZ.LogPlaneLink
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! One ordered integral, at every possible interior split including the endpoints. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window QFT.InIn
variable {w : Cutoffs} (g : Path w) (a b : Bool) (k m : ℝ)
    {F : ℂ → ℂ} {x : ℝ}

lemma tie (x : ℝ) :
    kernel a b k m false (g.z a x) (g.z b x) = kernel a b k m true (g.z a x) (g.z b x) := by
  cases a <;> cases b <;> first | rfl | exact mul_comm _ _

def leaf (F : ℂ → ℂ) (x : ℝ) :=
  ∫ y, g.jac b y * (F (g.z b y) * bond g a b k m x y) ∂window w

theorem leaf_eval (hf : Differentiable ℂ F) (hx : x ∈ Icc w.a w.b) :
    leaf g a b k m F x = answer a b k m F (g.z b w.a) (g.z b w.b) (g.z a x) := by
  let D := fun y => g.d b y * (F (g.z b y) * bond g a b k m x y)
  let L := fun o y => g.d b y * (F (g.z b y) * kernel a b k m o (g.z a x) (g.z b y))
  have left : EqOn D (L true) (uIcc w.a x) := by
    rw [uIcc_of_le hx.1]
    intro y hy
    rcases hy.2.eq_or_lt with e|e
    · subst y
      simp only [D,L,bond,lt_self_iff_false,decide_false,tie]
    · simp only [D,L,bond,decide_eq_true e]
  have right : EqOn D (L false) (uIcc x w.b) := by
    rw [uIcc_of_le hx.2]
    intro y hy
    simp only [D,L,bond,decide_eq_false (not_lt_of_ge hy.1)]
  have u : uIcc w.a x ⊆ Icc w.a w.b := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have v : uIcc x w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1
  have l : IntervalIntegrable D volume w.a x := IntervalIntegrable.congr
    (left.mono Ioc_subset_Icc_self).symm (g.regular b (hf.mul (kernel_entire a b k m true _)) u)
  have r : IntervalIntegrable D volume x w.b := IntervalIntegrable.congr
    (right.mono Ioc_subset_Icc_self).symm (g.regular b (hf.mul (kernel_entire a b k m false _)) v)
  rw [leaf,g.change_var b (hx.1.trans hx.2) (fun y => F (g.z b y) * bond g a b k m x y)]
  change (∫ y in w.a..w.b, D y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals l r,
    intervalIntegral.integral_congr left,intervalIntegral.integral_congr right]
  dsimp only [L]
  rw [part_eval g a b k m hf u true _,part_eval g a b k m hf v false _,split_point]
end MWZ.LogPlane
