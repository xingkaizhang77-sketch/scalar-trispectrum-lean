module
public import MWZ.CutClock
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {i j : Vec}
def flatPart (k : ℝ) (q a : Bool) (v : ℝ) :=
  let E := endpoint p q v
  I * MWZ.sign a * extNorm k ^ 2 * (2*(k:ℂ))^(-s E.w) *
    ∫ x in -(2*k)*w.b..-(2*k)*w.a, Ray.density E (I*MWZ.sign a) x

lemma flatten (k : ℝ) (q a : Bool) (v : ℝ) :
    I * MWZ.sign a * (∫ t in w.a..w.b, scaled p k q a v t) =
    flatPart w p k q a v := by
  let E := endpoint p q v
  let F := fun x : ℝ => Ray.density E (I*MWZ.sign a) x
  have h := intervalIntegral.smul_integral_comp_mul_left (a := w.a) (b := w.b) F (-(2*k))
  rw [intervalIntegral.integral_symm (a := -(2*k)*w.b) (b := -(2*k)*w.a),
    Complex.real_smul] at h
  have d : scaled p k q a v = fun t : ℝ =>
      (2*(k:ℂ)*extNorm k^2*(2*(k:ℂ))^(-s E.w)) * F (-(2*k)*t) := by
    funext t
    simp only [scaled,E,F,ofReal_mul,ofReal_neg,ofReal_ofNat,neg_mul,mul_neg]
  rw [d,intervalIntegral.integral_const_mul,flatPart]
  rw [← neg_eq_iff_eq_neg.mpr h]
  simp only [F,E,ofReal_neg,ofReal_mul,ofReal_ofNat]
  ring

theorem finite_part (hj : 0 < mag j) (q a : Bool) (v : ℝ) :
    physicalPart w p i j q a v =
      flatPart w p (mag j) q a v -
      I * MWZ.sign a * ∫ x in w.a..w.b, correction p i j q a v x := by
  let W := w.window (freq p q) v
  let U := Dyson.leg (mag j) a
  let E := endpoint p q v
  have h1 := (W.int (U.cf.mul U.cf)).const_mul E.u
  have h2 := (W.int (ccross U U (-(mag j:ℂ)^2))).const_mul E.v
  have h3 : Bulk.Reg (fun x : ℝ => (mag (i+j):ℂ)^2/2 * E.v * (x:ℂ)^2 * (U.f x)^2) :=
    (continuousOn_const.mul (continuous_ofReal.continuousOn.pow 2)).mul (U.cf.pow 2)
  have a1 : IntervalIntegrable (scaled p (mag j) q a v) volume w.a w.b := by
    refine IntervalIntegrable.congr ?_ (h1.add h2)
    intro x hx
    have hn : x < 0 := mem_Iio.mp (W.neg (uIoc_subset_uIcc hx))
    dsimp only [scaled]
    rw [← Ray.physical_density E (freq p q) v rfl hj hn a]
    simp only [rhs,W,U,E,Cutoffs.window,Pi.mul_apply,Ray.current,ofReal_neg,ofReal_pow]
    ring
  have a2 : IntervalIntegrable (correction p i j q a v) volume w.a w.b := by
    refine IntervalIntegrable.congr ?_ (W.int h3)
    intro x _
    simp only [correction,W,U,E,rhs,Cutoffs.window]
  rw [physicalPart,intervalIntegral.integral_sub a1 a2,mul_sub,flatten]

def realEnd (s : ℝ) (_i j : Vec) (q : Bool) :=
  weighted s p.m (flatPart w p (mag j) q)
def spatialEnd (s : ℝ) (i j : Vec) (q : Bool) :=
  weighted s p.m fun a v => I*MWZ.sign a * ∫ x in w.a..w.b, correction p i j q a v x
def boundaryEnd (s : ℝ) (i j : Vec) (q : Bool) :=
  weighted s p.m (edgePart w p i j q)

theorem ends (hj : 0 < mag j) (s : ℝ) (q : Bool) :
    physicalHalf w p s i j q = realEnd w p s i j q - spatialEnd w p s i j q +
      boundaryEnd w p s i j q := by
  funext b a
  simp only [physicalHalf,realEnd,spatialEnd,boundaryEnd,Pi.add_apply,Pi.sub_apply,
    weighted,finite_part w p hj,mul_sub,Finset.sum_sub_distrib]
end MWZ.Window.Split
