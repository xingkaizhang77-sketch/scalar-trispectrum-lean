module
public import MWZ.JoinContact
public import MWZ.JoinPast
/-! At each fixed initial time remove only the direct power. The
remaining finite homogeneous mode is evaluated before the past mean. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe

variable (p : Model) {i j : Vec} (hj : 0<mag j) (q b : Bool) {v a : ℝ}

lemma turn (y : Bool) (hv : v^2=p.m^2) :
    First (fun w => localEdge w p hj q y true v w.b - localEdge w p hj q y false v w.b) 0 := by
  apply vanish
  intro a ha
  have z := (Flux.last_value p hj q y ha hv true).sub (Flux.last_value p hj q y ha hv false)
  simp only [sub_sub_sub_cancel_right,sub_self] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [closing,Flux.movingEnd,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩),
    dite_eq_left (mem_Iio.mp ht),restrictTo]

lemma side (y : Bool) (hv : v^2=p.m^2) :
    First (fun w => sides w p hj q y b v - last p j q y v w) 0 := by
  have u := (turn p hj q y hv).scale (if b then 1 else 0)
  have r := u.sub (Join.past_edge p hj q y hv b)
  simp only [mul_zero,sub_zero] at r
  apply r.change
  intro w _
  rw [last,dite_eq_left hj,endpoints]
  cases b <;> simp;ring

include hj in
lemma surface (eq : mag i = mag j) (hv : v^2=p.m^2) :
    First (fun w => edgePart w p i j q b v - common p i j q b v w) 0 := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have d {k : Vec} (h : 0 < mag k) :=
    (side p h q b true hv).add (side p h q b false hv)
  have t := ((d hj).add (d hi)).scale (-(Moving.phase b * multiplier p)/(2*Δ v))
  rw [zero_add,zero_add,mul_zero] at t
  apply t.change
  intro w _
  simp only [edgePart,oneSide,dite_eq_left hj,dite_eq_left hi,common,Moving.phase,pinch]
  ring

include hj in
lemma flat (_eq : mag i = mag j) (hz : i+j=0) (hv : v^2=p.m^2) :
    First (fun w => volumePart w p i j q b v + localCT p j q b v w)
      (out p j q b v) := by
  let E := Split.endpoint p q v
  have hn := Moving.ne p hv
  have h := (((early_contact p hj q b hn).scale E.u).add
    ((early_gradient p hj q b hn).scale E.v)).scale (Moving.phase b)
  have d : scalar i j = -mag j^2 := by
    rw [eq_neg_of_add_eq_zero_left hz,mag_square];simp [scalar,Finset.sum_neg_distrib]
  convert h.change (G := fun w => volumePart w p i j q b v + localCT p j q b v w) ?_ using 1
  · simp only [out,End.answer,E,Split.endpoint];ring
  intro w _
  have e : gradient w p i j q b v = Moving.grad p (mag j) q b v w := by
    simp only [gradient,d,Moving.grad,ofReal_neg,ofReal_pow]
    rfl
  simp only [volumePart,localCT,Moving.phase,e,E,Split.endpoint]
  ring

include hj in
lemma actual (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) (u : Bool) :
    First (fun w => Common.actual p i j q w b (index p.m u))
      ((out p j q - Flux.residue p (mag j) q) b (index p.m u)) := by
  let v := index p.m u
  have hv := Flux.index_sq u p
  have h : First (fun w => Common.diff p i j q w b v)
      (Flux.residue p (mag j) q b v) := by
    refine make (f := fun a => Flux.atStart p hj q a b v) ?_ (Mean.from_past p hj q hl b u)
    intro a ha
    apply (Flux.late p hj q b eq ha hv).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [closing,Common.diff,v,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩),
      dite_eq_left (mem_Iio.mp ht),Surface.identify p q b hv]
  have k := ((flat p hj q b eq hz hv).add (surface p hj q b eq hv)).sub h
  rw [add_zero] at k
  apply k.change
  intro w hw
  have f := congrFun (congrFun (Common.fix p i j q w) b) v
  simp only [v,Local.fp,Local.edge,Pi.add_apply,branch_exact w p hw hj eq q b hv] at f
  dsimp only [v];linear_combination f
end MWZ.Join
