module
public import MWZ.SectorDCT
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Unexpanded propagation. Each heavy line is counted exactly twice, once at each end. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable {u : Cutoffs} (g : Path u) (a b c d : Bool) (s m k r : ℝ) (F G J K : SourceFn)
lemma est2 (x y : ℝ) :
    ‖twoBody g a b s m F G x y‖ ≤
    charge g a F (amp s m) x * charge g b G (amp s m) y := by
  simp only [twoBody,norm_mul,charge]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (link g a b s m x y) (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)

lemma est3 (t : Times 3) :
    ‖threeBody g a b c s m r F G K t‖ ≤
    charge g a F (amp s m) (t 0) *
    charge g b G (fun z => amp s m z * amp r m z) (t 1) *
    charge g c K (amp r m) (t 2) := by
  rw [threeBody,norm_mul,norm_mul]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (est2 g b c r m G K (t 1) (t 2)) (norm_nonneg _))
    (link g a b s m (t 0) (t 1)) (norm_nonneg _) (by unfold charge; positivity))
  simp only [charge,norm_mul]
  exact le_of_eq (by ring)

lemma est4 (t : Times 4) :
    ‖fourBody g a b c d s m k r F G J K t‖ ≤
    charge g a F (fun z => amp s m z * amp k m z) (t 0) *
    charge g b G (fun z => amp s m z * amp r m z) (t 1) *
    charge g c J (amp k m) (t 2) * charge g d K (amp r m) (t 3) := by
  rw [fourBody,norm_mul,norm_mul]
  apply le_trans (mul_le_mul (mul_le_mul (est2 g a c k m F J (t 0) (t 2))
    (est2 g b d r m G K (t 1) (t 3)) (norm_nonneg _) (by unfold charge; positivity))
    (link g a b s m (t 0) (t 1)) (norm_nonneg _) (by unfold charge; positivity))
  simp only [charge,norm_mul]
  exact le_of_eq (by ring)
end MWZ.Sector
