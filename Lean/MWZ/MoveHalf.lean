module
public import MWZ.MoveGradient
public import MWZ.CutConj
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (eq : mag i = mag j)
    (q a : Bool) {v : ℝ}

def out (j : Vec) (q a : Bool) (v : ℝ) :=
  let E := Split.endpoint p q v
  phase a * size (mag j) E.w * E.answer (phase a)

def localCT (j : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  let E := Split.endpoint p q v
  phase a * E.u * ct (mag j) E.w w

include hj in
theorem read_flat (v : ℝ) :
    Reads (fun w => flatPart w p (mag j) q a v + localCT p j q a v w)
      (out p j q a v) := by
  let E := Split.endpoint p q v
  have h := (((read_contact p (mag j) q a v hj).scale E.u).add
    ((read_grad p (mag j) q a v hj).scale E.v)).scale (phase a)
  have e : mag (-j) = mag j := by simp [mag,scalar]
  have d : scalar (-j) j = -mag j^2 := by rw [mag_square]; simp [scalar,Finset.sum_neg_distrib]
  have z : mag (-j+j) = 0 := by simp [mag,scalar]
  convert reads_window h (G := fun w => flatPart w p (mag j) q a v + localCT p j q a v w) ?_ using 1
  · simp only [out,End.answer,E,Split.endpoint]
    ring
  intro w _
  have u := (physical_eq w p q a v hj e).trans (finite_part w p hj q a v)
  simp only [Split.correction,z,ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,mul_zero,
    intervalIntegral.integral_zero,sub_zero,volumePart,gradient,d,ofReal_neg,ofReal_pow] at u
  rw [← u]
  simp only [localCT,phase,Pi.smul_apply,smul_eq_mul,Pi.add_apply,E,Split.endpoint,grad,
    Dyson.leg,Bulk.external,light]
  ring

def last (p : Model) (j : Vec) (q y : Bool) (v : ℝ) (w : Cutoffs) :=
  if h : 0 < mag j then localEdge w p h q y false v w.b else 0

include hj in
theorem drop_side (y : Bool) (hv : v^2=p.m^2) :
    Reads (fun w => sides w p hj q y a v - last p j q y v w) 0 := by
  let X := if a then (1:ℂ) else 0
  let Y := if a then (0:ℂ) else -1
  apply reads_window (moving_ends p hj q y hv X Y X)
  intro w _
  rw [last,dite_eq_left hj,endpoints]
  cases a <;> simp [X,Y]; ring

def common (i j : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  phase a * multiplier p * pinch (Δ v)
    (last p j q true v w + last p j q false v w +
      (last p i q true v w + last p i q false v w))

include hj eq in
theorem drop_edge (hv : v^2=p.m^2) :
    Reads (fun w => edgePart w p i j q a v - common p i j q a v w) 0 := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have d {k : Vec} (h : 0 < mag k) :=
    (drop_side p h q a true hv).add (drop_side p h q a false hv)
  have t := ((d hj).add (d hi)).scale (-(phase a * multiplier p)/(2*Δ v))
  rw [zero_add,zero_add,mul_zero] at t
  apply reads_window t
  intro w _
  simp only [edgePart,oneSide,dite_eq_left hj,dite_eq_left hi,common,phase,pinch,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply]
  ring

def restore (i j : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  phase a * (∫ t in w.a..w.b, correction p i j q a v t)

def cutBranch (i j : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  rawAt w p i j q a v + restore p i j q a v w +
    localCT p j q a v w - common p i j q a v w

include hj eq in
theorem read_raw (hv : v^2=p.m^2) :
    Reads (cutBranch p i j q a v) (out p j q a v) := by
  have h := (read_flat p hj q a v).add (drop_edge p hj eq q a hv)
  rw [add_zero] at h
  apply reads_window h
  intro w hw
  simp only [cutBranch,branch_exact w p hw hj eq q a hv,physical_eq w p q a v hj eq,
    finite_part w p hj q a v,Pi.add_apply,restore,phase]
  ring
end MWZ.Moving
