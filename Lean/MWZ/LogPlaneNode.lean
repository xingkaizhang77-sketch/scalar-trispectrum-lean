module
public import MWZ.LogPlaneVertex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! At each vertex the scale factor and the analytic Jacobian give η⁻³. Match the original measure, each external leg and the optional real switching factors exactly. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window
variable (w : Cutoffs) (p : Model) (b : Bool) (e : ℝ) (q : Bool) {i j : Vec} {t : ℝ}

def switch (e t : ℝ) := (Real.exp (-(e * ‖t‖)) : ℂ)
def volumeTerm (S : Source) (z : ℂ) :=
  ((eta z)^3)⁻¹ * exp (e*eta z) * (I*MWZ.sign b*interaction p z S)

lemma vol_diff (S : Source) : Differentiable ℂ (volumeTerm p b e S) := by
  have d : Differentiable ℂ eta := by unfold eta; fun_prop
  exact ((((d.pow 3).inv fun z => pow_ne_zero 3 (neg_ne_zero.mpr (exp_ne_zero z))).mul
    ((d.const_mul (e:ℂ)).cexp))).mul ((interaction_diff p S).const_mul _)

lemma vol_edge (ht : t < 0) (S : Source) :
    (straight w).jac b t * volumeTerm p b e S (edge t) = switch e t * ins p S b t := by
  have h := ofReal_ne_zero.mpr ht.ne
  rw [volumeTerm,interaction_edge p ht,edge_eta ht,switch,Real.norm_eq_abs,abs_of_neg ht,
    mul_neg,neg_neg,ofReal_exp,ofReal_mul]
  simp only [Path.jac,straight,ins]
  field_simp

def pair (i j : Vec) (x : Option Bool) : SourceFn :=
  ⟨fun z => volumeTerm p b e (.charged q x i j) z *
      (2 * lamp b i (timeFlag x) z * lamp b j (timeFlag x) z),
    (vol_diff p b e _).mul (((light_diff b i _).const_mul _).mul (light_diff b j _))⟩
def center (i : Vec) : SourceFn :=
  ⟨fun z => volumeTerm p b e .current z * lamp b i true z, (vol_diff p b e _).mul (light_diff b i _)⟩
def mix (j : Vec) (y : Bool) : SourceFn :=
  ⟨fun z => volumeTerm p b e (.mixing q y) z * lamp b j y z, (vol_diff p b e _).mul (light_diff b j _)⟩

lemma pair_real (hi : 0 < mag i) (hj : 0 < mag j) (ht : t < 0) (x : Option Bool) :
    node (straight w) b (pair p b e q i j x) t =
      switch e t * ins p (.charged q x i j) b t *
        (2 * Window.external i (timeFlag x) b t * Window.external j (timeFlag x) b t) := by
  simp only [node,pair,show (straight w).z b t = edge t by rfl,
    light_edge b i _ hi ht,light_edge b j _ hj ht,← mul_assoc,vol_edge w p b e ht]

lemma center_real (hi : 0 < mag i) (ht : t < 0) :
    node (straight w) b (center p b e i) t =
      switch e t * ins p .current b t * Window.external i true b t := by
  simp only [node,center,show (straight w).z b t = edge t by rfl,
    light_edge b i _ hi ht,← mul_assoc,vol_edge w p b e ht]

lemma mix_real (hj : 0 < mag j) (ht : t < 0) (y : Bool) :
    node (straight w) b (mix p b e q j y) t =
      switch e t * ins p (.mixing q y) b t * Window.external j y b t := by
  simp only [node,mix,show (straight w).z b t = edge t by rfl,
    light_edge b j _ hj ht,← mul_assoc,vol_edge w p b e ht]
end MWZ.LogPlane
