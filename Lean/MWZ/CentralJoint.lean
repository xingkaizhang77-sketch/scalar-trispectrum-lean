module
public import MWZ.CentralResult
/-! One ordered SK prescription for both local frequencies and both cross terms.
On the square, use the earlier ordering. Put the signed change of ordering
back on the triangle, with its integer jet removed before integration. -/
open Complex Filter Clock Clock.InIn Clock.Bulk MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

def earlier (P Q : End) (a b e x y : ℝ) :=
  InIn.sk a b (P.k I e x) (P.k (-I) e x) (conj (Q.k (-I) e y)) (conj (Q.k I e y)) False

lemma change_order (P Q : End) (R a b e x y : ℝ) :
    contour P Q R a b e x y = earlier P Q a b e x y + commutator P Q R a b e x y := by
  simp [contour,earlier,InIn.commutator,time_split]

def fixed (P Q : End) (a b : ℝ) : InIn.Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹, earlier P Q a b e x y) + subtractions P Q a b e r

lemma fixed_eq (P Q : End) (R a b e r : ℝ) :
    fixed P Q a b e r = inin P Q R a b e r := by
  simp only [inin,change_order,add_sub_cancel_right,fixed]

variable (p : Model) (n : ℕ) (K : Mom)
def jump (h : ℝ) (u : Bool) (e x y : ℝ) :=
  let E := endAt p u
  let a := left p u
  let b := right p u
  cis (E.w * Real.log (1/h)) * (contour E E (Real.exp (Real.log (1/h))) a b e x y -
    earlier E E a b e x y)

lemma jump_eq {h : ℝ} (hh : 0 < h) (u : Bool) (e x y : ℝ) :
    jump p h u e x y = branchKernel p h u e x y := by
  simp only [jump,branchKernel,change_order,add_sub_cancel_left,Real.exp_log (one_div_pos.mpr hh)]

def triangular (h : ℝ) (u : Bool) : InIn.Reg := fun e r =>
  ∫ z, (squareCut h r).indicator (fun t =>
    let x := h*t.1*t.2
    let y := t.2
    (↑(h*y):ℂ) * (factor h * jump p h u e x y - removed p n u h e x y)) z ∂Ordered.planeMeasure

lemma triangular_eq {h : ℝ} (hh : 0<h) (u : Bool) :
    triangular p n h u = truncated p n u h := by
  funext e r
  simp only [triangular,truncated,jump_eq p hh]
  rfl

def diagonalSK (h : ℝ) (u : Bool) : InIn.Reg := fun e r =>
  let E := endAt p u
  cis (E.w * Real.log (1/h)) * fixed E E (left p u) (right p u) e r +
    triangular p n h u e r / factor h

def crossSK (P Q : End) (R : ℝ) : InIn.Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹, contour P Q R 1 1 e x y) + subtractions P Q 1 1 e r

lemma cross_eq (P Q : End) (R e r : ℝ) :
    crossSK P Q R e r = inin P Q R 1 1 e r := by
  simp only [crossSK,inin,mixed,sub_zero]

def joint (s : ℝ) : InIn.Reg := fun e r =>
  let h := ratio K
  let L := Real.log (1/h)
  let z := conj (BD.late (-p.m))*BD.late p.m*mixedPhase p K s
  let D := diagonalSK p n h false e r + diagonalSK p n h true e r +
    (cis (p.l*L)*z)*crossSK (endAt p true) (endAt p false) (Real.exp L) e r +
    (cis (p.l*L)*conj z)*crossSK (endAt p false) (endAt p true) (Real.exp L) e r
  units (low K) (high K) * (D + conj D)

lemma joint_eq (hh : 0 < ratio K) (s : ℝ) :
    joint p n K s = contourFP p K n s := by
  funext e r
  have a : (endAt p false).w = p.l - p.m := by
    simp [endAt,endpoint,Split.freq,index,sub_eq_add_neg]
  have b : (endAt p true).w = p.l + p.m := by simp [endAt,endpoint,Split.freq,index]
  have f : conj (factor (ratio K)) = factor (ratio K) := by simp [factor]
  simp only [joint,diagonalSK,cross_eq,triangular_eq p n hh,
    fixed_eq _ _ (Real.exp (Real.log (1/ratio K))),a,b,contourFP,rectangle,
    BD.exchangeEnds,orderedPart,pack,plusConjugate,Fintype.sum_bool,
    left,right,index,ite_true,Bool.false_eq_true,ite_false,neg_neg,map_add,map_div₀,f]
  ring
end MWZ.Central
