module
public import MWZ.CentralWeight
/-! The two limits of the inner interval are the common late time
and (k/l)y. The latter follows from the ordering itself. -/
open Complex MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Original.Bridge
variable (w : Cutoffs) (p : Model) (K : Mom) {k l : ℝ}

lemma change (a b k : ℝ) (F : Wave) :
    (∫ t in a..b, 2*(k:ℂ) * F (coord k t)) = ∫ t in coord k b..coord k a, F t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b) F (-(2*k))
  rw [intervalIntegral.integral_symm (a := -(2*k)*b) (b := -(2*k)*a),Complex.real_smul] at h
  simp only [coord,← neg_mul_eq_mul_neg,intervalIntegral.integral_const_mul]
  simp only [neg_mul] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  push_cast
  ring

def box (k l : ℝ) (F : ℝ → ℝ → ℂ) :=
  ∫ y in coord l w.b..coord l w.a, ∫ x in coord k w.b..(k/l)*y, F x y

def units (k l : ℝ) := (↑(hardScale k k * hardScale l l):ℂ)

lemma rescale (F : ℝ → ℝ → ℂ) (hl : 0 < l) :
    wedge w (fun x t => norm k l * F (coord k x) (coord l t)) =
    units k l * box w k l F := by
  unfold box wedge
  rw [← change w.a w.b l,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show k/l*coord l t = coord k t by unfold coord; field_simp,
    ← change t w.b k,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [norm,units,ofReal_mul]
  ring

def orderedBulk (k l : ℝ) (e : ℝ) := units k l * box w k l (sumKernel p (k/l) e)

theorem normalized (hw : w.a ≤ w.b) (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (eq : mag (K 0) = mag (K 1)) (eq' : mag (K 2) = mag (K 3))
    (hi : K 0 + K 1 = 0) (hz : K 2 + K 3 = 0) :
    account w p K (propagation w) = orderedBulk w p (mag (K 1)) (mag (K 3)) 0 := by
  rw [folded w p K hw hj hl eq eq' hi hz,orderedBulk,← rescale w _ hl]
  exact wedge_congr w hw fun _ _ ht hx => sk p hj hl hx ht

end MWZ.Central
