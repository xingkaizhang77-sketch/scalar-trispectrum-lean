module
public import MWZ.ReturnLimits
/-! Return the two SK weights to the finite-part change of field. Equal branch weights cancel the surface already at the level of the ordered limits. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) (S : Schedule) (hj : 0<mag j) (hl : 0<p.l) (u : Bool)

def block (j : Vec) (w : Cutoffs) (x : ℝ) : Block := fun b v => integral p S j b v w x

theorem packet_value (k : ℝ) :
    Join.packet p u (Fields.extra p k) = Fields.shiftAt p k (index p.m u) := by
  have e : Join.packet p u (Fields.extra p k) =
      deltaWeight p.m 1 u u * Fields.extra p k true (index p.m u) := by
    simp only [Join.packet,Fintype.sum_bool,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
      Fintype.sum_unique,Split.amp,Bool.not_not,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false,Fields.flip]
    ring
  rw [e,Flux.jump u (show 0<p.m from Action.mu_pos p.principal),Fields.extra_eq]
  have n := ofReal_ne_zero.mpr (Moving.ne p (Flux.index_sq u p))
  field_simp

include hj hl
theorem unequal :
    Read (fun w x => Join.packet p u (block p S j w x))
      (Fields.shiftAt p (mag j) (index p.m u)) := by
  rw [← packet_value p u]
  simp only [Join.packet,Fintype.sum_bool]
  exact ((result p S hj (Flux.index_sq u p) hl (!true)).scale _).add
    ((result p S hj (Flux.index_sq u p) hl (!false)).scale _)

theorem equal :
    Read (fun w x => Moving.sumAt (index p.m u) (block p S j w x)) 0 := by
  have r := (result p S hj (Flux.index_sq u p) hl true).add
    (result p S hj (Flux.index_sq u p) hl false)
  rw [Fields.flip,add_neg_cancel] at r
  exact r

theorem shift_ne (ha : p.α ≠ 0) (hc : p.c ≠ 0) :
    Fields.shiftAt p (mag j) (index p.m u) ≠ 0 := by
  have g := Flux.final_ne (index p.m u) p false hj hl ha hc (Flux.index_sq u p)
  have r : Fields.extra p (mag j) true (index p.m u) ≠ 0 := by
    have n := ofReal_ne_zero.mpr p.scale_pos.ne'
    simp only [Fields.extra,Fields.scaleF,Moving.phase,MWZ.sign,ite_true]
    exact mul_ne_zero (div_ne_zero (by simp) (pow_ne_zero 2 n))
      (mul_ne_zero (by simp [n]) g)
  rw [Fields.extra_eq] at r
  exact right_ne_zero_of_mul r
end MWZ.Return
