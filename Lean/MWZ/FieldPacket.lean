module
public import MWZ.FieldIdentity
/-! Put the SK weights back before comparing fields. Opposite
placements are different even when the coupling c equals one. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

def shiftAt (k v : ℝ) :=
  -2*I*extNorm k * Arm.homogeneous p k false (-v)/p.Λ

lemma flip (k v : ℝ) : extra p k false v = -extra p k true v := by
  simp [extra,scaleF,Moving.phase,MWZ.sign]
  ring

theorem unweighted (j : Vec) (v : ℝ) :
    sumAt v (converted p j) = sumAt v (Common.arm p j false) := by
  simp only [converted,sumAt,Pi.add_apply,flip]
  ring

lemma extra_eq (k v : ℝ) :
    extra p k true v = -(2*(v:ℂ))*shiftAt p k v := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [extra,scaleF,Moving.phase,MWZ.sign,ite_true,Flux.final,shiftAt,
    Arm.homogeneous,Flux.signed,Bool.false_eq_true,ite_false,sub_eq_add_neg]
  unfold ix
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem weighted (j : Vec) (u : Bool) :
    Join.packet p u (converted p j) =
      Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u) := by
  have e : Join.packet p u (extra p (mag j)) =
      deltaWeight p.m 1 u u * extra p (mag j) true (index p.m u) := by
    simp only [Join.packet,Fintype.sum_bool,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
      Fintype.sum_unique,amp,Bool.not_not,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,flip]
    ring
  rw [converted,show Join.packet p u (Common.arm p j false + extra p (mag j)) =
    Join.packet p u (Common.arm p j false) + Join.packet p u (extra p (mag j)) by
      simp only [Join.packet,Pi.add_apply,mul_add,Finset.sum_add_distrib],
    e,Flux.jump u (show 0<p.m from Action.mu_pos p.principal),extra_eq]
  have n := ofReal_ne_zero.mpr (Moving.ne p (Flux.index_sq u p))
  field_simp

theorem local_coeff (K : Mom) (u : Bool) :
    Join.packet p u (converted p (K 1)) * sumAt (index p.m (!u)) (Common.arm p (K 3) true) =
      Cross.amplitudes p K false u + shiftAt p (mag (K 1)) (index p.m u) *
        sumAt (index p.m (!u)) (Common.arm p (K 3) true) := by
  rw [weighted,(Arm.both p K false u).1,add_mul]
  rfl

theorem measured {i j : Vec} (hj : 0<mag j) (eq : mag i = mag j) (hz : i+j=0)
    (hl : 0<p.l) (hc : p.c=1) (u : Bool) :
    Join.First (fun w => Join.packet p u
      (fun b _ => exchange p hj (Flux.index_sq u p) b w))
      (Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u)) := by
  rw [← weighted]
  simp only [Join.packet,Fintype.sum_bool]
  exact ((unit_c p hj (!true) eq hz hl hc u).scale _).add
    ((unit_c p hj (!false) eq hz hl hc u).scale _)
end MWZ.Fields
