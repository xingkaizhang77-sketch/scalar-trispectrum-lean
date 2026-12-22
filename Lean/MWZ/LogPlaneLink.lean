module
public import MWZ.LogPlanePath
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Integrate a full Wightman line against an entire leaf source. On equal branches split exactly at the other endpoint's contour parameter. No late-time approximation. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window QFT.InIn
variable {w : Cutoffs} (g : Path w) (a b : Bool) (k m : ℝ)
def kernel (ord : Bool) (X Y : ℂ) :=
  propagator ord a b (pos k m X * neg k m Y) (neg k m X * pos k m Y)
def bond (x y : ℝ) := kernel a b k m (decide (y<x)) (g.z a x) (g.z b y)

lemma real_bond {k m x y : ℝ} (hk : 0 < k) (hm : m ≠ 0) (hx : x < 0) (hy : y < 0) :
    bond (straight w) a b k m x y =
      MWZ.line x y a b (heavy (BD.Schlafli.mode k m x) (BD.Schlafli.mode k m y)) := by
  rw [heavy_eq]
  simp only [bond,kernel,straight,edge,pos_real hk hm,neg_real hk hm,edge_time hx,edge_time hy]

def part (F : ℂ → ℂ) (ord : Bool) (X U V : ℂ) :=
  propagator ord a b
    (pos k m X * (prim (fun z => F z * neg k m z) V - prim (fun z => F z * neg k m z) U))
    (neg k m X * (prim (fun z => F z * pos k m z) V - prim (fun z => F z * pos k m z) U))

variable {F : ℂ → ℂ} {u v : ℝ}
lemma part_eval (hf : Differentiable ℂ F) (h : uIcc u v ⊆ Icc w.a w.b)
    (ord : Bool) (X : ℂ) :
    (∫ t in u..v, g.d b t * (F (g.z b t) * kernel a b k m ord X (g.z b t))) =
      part a b k m F ord X (g.z b u) (g.z b v) := by
  have piece (c : ℂ) {P : ℂ → ℂ} (hp : Differentiable ℂ P) :
      (∫ t in u..v, g.d b t * (F (g.z b t) * (c * P (g.z b t)))) =
        c * (prim (fun z => F z * P z) (g.z b v) - prim (fun z => F z * P z) (g.z b u)) := by
    rw [← g.ftc b (f := fun z => F z * P z) (hf.mul hp) h,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  cases a <;> cases b <;> cases ord <;>
    first | exact piece _ (pos_diff k m) | exact piece _ (neg_diff k m)

lemma kernel_entire (ord : Bool) (X : ℂ) : Differentiable ℂ (kernel a b k m ord X) := by
  cases a <;> cases b <;> cases ord <;>
    first | exact (pos_diff k m).const_mul _ | exact (neg_diff k m).const_mul _

def answer (F : ℂ → ℂ) (U V X : ℂ) :=
  part a b k m F true X U X + part a b k m F false X X V

lemma answer_diff (hf : Differentiable ℂ F) (U V : ℂ) :
    Differentiable ℂ (answer a b k m F U V) := by
  have d (P : ℂ → ℂ) (hp : Differentiable ℂ P) :
      Differentiable ℂ (prim (fun z => F z * P z)) :=
    fun z => (primitive (hf.mul hp) z).differentiableAt
  have h₁ := pos_diff k m
  have h₂ := neg_diff k m
  have h₃ := d _ h₁
  have h₄ := d _ h₂
  cases a <;> cases b <;> unfold answer <;> simp only [part,propagator,↓reduceIte,Bool.false_eq_true] <;> fun_prop

lemma split_point (F : ℂ → ℂ) (U V : ℂ) (x : ℝ) :
    part a b k m F true (g.z a x) U (g.z b x) +
    part a b k m F false (g.z a x) (g.z b x) V = answer a b k m F U V (g.z a x) := by
  cases a <;> cases b <;> first | rfl | (simp only [answer,part,propagator]; ring)
end MWZ.LogPlane
