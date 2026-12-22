module
public import MWZ.RayPhysical
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Control differences between any two choices of nonnegative switches. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

structure Near (x y : ℂ) (d B : ℝ) : Prop where
  xle : ‖x‖ ≤ B
  yle : ‖y‖ ≤ B
  delta : ‖x-y‖ ≤ d*B

variable {x y z u : ℂ} {d e B C : ℝ}
lemma Near.pos (h : Near x y d B) : 0≤B := (norm_nonneg _).trans h.xle
lemma Near.mul (h : Near x y d B) (j : Near z u e C) : Near (x*z) (y*u) (d+e) (B*C) := by
  have a := h.pos
  have b := j.pos
  constructor
  · rw [norm_mul];exact mul_le_mul h.xle j.xle (norm_nonneg _) a
  · rw [norm_mul];exact mul_le_mul h.yle j.yle (norm_nonneg _) a
  · rw [show x*z-y*u = (x-y)*z+y*(z-u) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul h.delta j.xle (norm_nonneg _) ((norm_nonneg _).trans h.delta))
      (mul_le_mul h.yle j.delta (norm_nonneg _) a)).trans
    exact le_of_eq (by ring)

lemma Near.const (h : ‖x‖≤B) : Near x x 0 B := ⟨h,h,by simp⟩
lemma Near.raise (h : Near x y d B) (j : B≤C) (p : 0≤d) : Near x y d C :=
  ⟨h.xle.trans j,h.yle.trans j,h.delta.trans (mul_le_mul_of_nonneg_left j p)⟩

lemma exp_gap {z : ℂ} (h : z.re≤0) : ‖exp z-1‖ ≤ 2*‖z‖ := by
  rcases le_total ‖z‖ 1 with i|i
  · exact Complex.norm_exp_sub_one_le i
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_exp]
  linarith [Real.exp_le_one_iff.mpr h]

lemma jump_exp (hz : z.re≤0) (hd : 0≤d) (he : d≤e) :
    ‖exp (e*z) - exp (d*z)‖ ≤ 2*|e-d| *‖z‖ := by
  have w (u : ℝ) (hu : 0≤u) : ((u:ℂ)*z).re ≤ 0 := by
    simpa using mul_nonpos_of_nonneg_of_nonpos hu hz
  rw [show exp (e*z) - exp (d*z) = (exp (↑(e-d)*z)-1)*exp (d*z) by
        rw [sub_mul,one_mul,← exp_add,ofReal_sub]; ring_nf]
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_exp _ |>.le.trans
    (Real.exp_le_one_iff.mpr (w d hd)))).trans
  simpa only [norm_mul,norm_real,Real.norm_eq_abs,mul_assoc] using
    exp_gap (w (e-d) (sub_nonneg.mpr he))

lemma switches (hz : z.re≤0) (he : 0≤e) (hd : 0≤d) {D : ℝ} (h : |e-d|≤D) :
    Near (exp (e*z)) (exp (d*z)) (2*D) (1+‖z‖) := by
  have a (u : ℝ) (hu : 0≤u) : ‖exp (u*z)‖≤1+‖z‖ := by
    rw [norm_exp]
    apply (Real.exp_le_one_iff.mpr _).trans (le_add_of_nonneg_right (norm_nonneg _))
    simpa using mul_nonpos_of_nonneg_of_nonpos hu hz
  refine ⟨a _ he,a _ hd,?_⟩
  have b : ‖exp (e*z)-exp (d*z)‖ ≤ 2*|e-d| *‖z‖ := by
    rcases le_total d e with j|j
    · exact jump_exp hz hd j
    rw [norm_sub_rev,abs_sub_comm]
    exact jump_exp hz he j
  exact b.trans (mul_le_mul (by gcongr) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans h)))

end MWZ.Pure
