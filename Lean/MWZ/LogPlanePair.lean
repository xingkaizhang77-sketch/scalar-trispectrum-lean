module
public import MWZ.LogPlaneLeaf
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Root and child integrals on a compact SK window. Branches, time ordering and both endpoint orientations are kept explicit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window MWZ.Window.Split QFT.InIn
structure SourceFn where
  f : ℂ → ℂ
  diff : Differentiable ℂ f

variable {w : Cutoffs} (g : Path w) (a b : Bool) (s m : ℝ)
    (F G : SourceFn) {n : ℕ}

def node (t : ℝ) := g.jac a t * F.f (g.z a t)
lemma node_reg (i : Fin n) : ContinuousOn (fun t => node g a F (t i)) (box w n) :=
  ((g.jac_cont a).mul (F.diff.continuous.comp_continuousOn (g.continuous a))).comp
    (continuous_apply i).continuousOn (fun _ ht => ht i (mem_univ _))

lemma bond_reg (i j : Fin n) :
    ContinuousOn (fun t => bond g a b s m (t i) (t j)) (box w n) := by
  have cont (o : Bool) :
      ContinuousOn (fun t => kernel a b s m o (g.z a (t i)) (g.z b (t j))) (box w n) := by
    have l := (g.continuous a).comp (continuous_apply (A := fun _ : Fin n => ℝ) i).continuousOn
      (show MapsTo (fun t => t i) (box w n) (Icc w.a w.b) from fun _ ht => ht i (mem_univ _))
    have r := (g.continuous b).comp (continuous_apply (A := fun _ : Fin n => ℝ) j).continuousOn
      (show MapsTo (fun t => t j) (box w n) (Icc w.a w.b) from fun _ ht => ht j (mem_univ _))
    have p := pos_diff s m
    have q := neg_diff s m
    cases a <;> cases b <;> cases o <;> first
      | exact (p.continuous.comp_continuousOn l).mul (q.continuous.comp_continuousOn r)
      | exact (q.continuous.comp_continuousOn l).mul (p.continuous.comp_continuousOn r)
  have e (t : Times n) : bond g a b s m (t i) (t j) =
      if t j < t i then kernel a b s m true (g.z a (t i)) (g.z b (t j))
      else kernel a b s m false (g.z a (t i)) (g.z b (t j)) := by
    by_cases h : t j < t i <;> simp [bond,h]
  simp_rw [e]
  refine ContinuousOn.if ?_ ((cont true).mono inter_subset_left) ((cont false).mono inter_subset_left)
  intro t ht
  have h : t j = t i := frontier_lt_subset_eq (continuous_apply j) (continuous_apply i) ht.2
  rw [h,tie]

def twoBody (x y : ℝ) :=
  node g a F x * (node g b G y * bond g a b s m x y)
lemma two_reg (i j : Fin n) :
    ContinuousOn (fun t => twoBody g a b s m F G (t i) (t j)) (box w n) :=
  (node_reg g a F i).mul ((node_reg g b G j).mul (bond_reg g a b s m i j))

def endpoints (w : Cutoffs) (g : Path w) (a : Bool) := (g.z a w.a,g.z a w.b)
def attach (U : ℂ × ℂ) : SourceFn :=
  ⟨fun z => F.f z * answer a b s m G.f U.1 U.2 z, F.diff.mul (answer_diff a b s m G.diff U.1 U.2)⟩

lemma attach_eval {x : ℝ} (hx : x ∈ Icc w.a w.b) :
    (∫ y, twoBody g a b s m F G x y ∂window w) =
      node g a (attach a b s m F G (endpoints w g b)) x := by
  unfold twoBody
  rw [integral_const_mul]
  simp only [node,attach,endpoints,← mul_assoc,← leaf_eval g a b s m G.diff hx,leaf]

def outer (U V : ℂ × ℂ) :=
  prim (attach a b s m F G V).f U.2 - prim (attach a b s m F G V).f U.1

theorem two_eval (hw : w.a ≤ w.b) :
    (∫ t : Times 2, twoBody g a b s m F G (t 0) (t 1) ∂base (window w) 2) =
      outer a b s m F G (endpoints w g a) (endpoints w g b) := by
  rw [two w (twoBody g a b s m F G) (two_reg g a b s m F G 0 1)]
  refine Eq.trans ?_ (g.eval a hw (attach a b s m F G (endpoints w g b)).diff)
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal w).support] with x hx
  exact attach_eval g a b s m F G hx
end MWZ.LogPlane
