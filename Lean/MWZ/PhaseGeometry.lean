module
public import MWZ.PhaseConclusion
/-! Explicit soft families exist for every pair of positive hard scales,
including identical scales. The two transverse axes are orthogonal. -/
open Filter Set Clock
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe.Geometry
open MWZ.Window MWZ.Link
def transverse (k s : ℝ) := Real.sqrt (k^2-(s/2)^2)
def left (k s : ℝ) (x : ℝ) : Vec := ![x * transverse k s,0,s/2]
def right (k s : ℝ) (x : ℝ) : Vec := ![0,x * transverse k s,-s/2]
def quad (k u s : ℝ) := mom (left k s 1) (left k s (-1)) (right u s 1) (right u s (-1))

variable {k u s : ℝ} (hk : 0 < k) (hu : 0 < u)
lemma tpos (hk : 0<k) (hs : s ∈ Icc 0 k) : 0<k^2-(s/2)^2 := by
  nlinarith [hs.1,hs.2,mul_self_le_mul_self hs.1 hs.2]
lemma length (hk : 0 < k) (hs : s ∈ Icc 0 k) (x : ℝ) (h : x^2=1) :
    mag (left k s x) = k ∧ mag (right k s x) = k := by
  have z := Real.sq_sqrt (tpos hk hs).le
  have t : x * transverse k s * (x * transverse k s) + s / 2 * (s / 2) = k ^ 2 := by
    rw [show x * transverse k s * (x * transverse k s) = x^2 * (transverse k s)^2 by ring,
      h,one_mul,transverse,z]
    ring
  constructor <;> simp [mag,scalar,left,right,Fin.sum_univ_succ,t,Real.sqrt_sq hk.le,neg_div]

lemma duo (k u s : ℝ) :
    left k s 1 + left k s (-1) = ![0,0,s] ∧
    right u s 1 + right u s (-1) = ![0,0,-s] := by
  constructor <;> ext i <;> fin_cases i <;> simp [left,right]

lemma total (k u s : ℝ) : left k s 1 + left k s (-1) + right u s 1 + right u s (-1) = 0 := by
  rw [add_assoc _ (right u s 1), (duo k u s).1,(duo k u s).2]
  ext i
  fin_cases i <;> simp

lemma pair (k u : ℝ) (hs : 0<s) :
    mag (left k s 1 + left k s (-1)) = s ∧ mag (right u s 1 + right u s (-1)) = s := by
  rw [(duo k u s).1,(duo k u s).2]
  simp [mag,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq hs.le]

include hk hu
lemma mix (hs : s ∈ Icc 0 (min k u)) (x y : ℝ) (hx : x^2=1) (hy : y^2=1) :
    0<mag (left k s x + right u s y) := by
  have j := Real.sqrt_pos_of_pos (tpos hk ⟨hs.1,hs.2.trans (min_le_left _ _)⟩)
  have l := Real.sqrt_pos_of_pos (tpos hu ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  have a : 0 < transverse k s := j
  have b : 0 < transverse u s := l
  apply Real.sqrt_pos_of_pos
  simp [scalar,Fin.sum_univ_succ,left,right,← sq,mul_pow,hx,hy,neg_div]
  positivity

lemma lengths (hs : s ∈ Icc 0 (min k u)) :
    mag (left k s 1) = k ∧ mag (left k s (-1)) = k ∧
    mag (right u s 1) = u ∧ mag (right u s (-1)) = u := by
  have j : s ∈ Icc 0 k := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have l : s ∈ Icc 0 u := ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  exact ⟨(length hk j 1 (by norm_num)).1,(length hk j (-1) (by norm_num)).1,
    (length hu l 1 (by norm_num)).2,(length hu l (-1) (by norm_num)).2⟩
end MWZ.Probe.Geometry
