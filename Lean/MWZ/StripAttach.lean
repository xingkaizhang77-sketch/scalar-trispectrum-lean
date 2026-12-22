module
public import MWZ.StripPacket
/-! The three kinds of attachment on the earlier side of the cut. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

def jet (F : Row) (B : ℂ) := rank 4 (fun x => F x - B*(x.1:ℂ)^3)
def ext (k : ℝ) (b : Bool) (z : ℝ × ℝ) := (Dyson.leg k b).f z.1
def sp (k : ℝ) (b : Bool) (z : ℝ × ℝ) := (Trace.speed k b).f z.1
def direct (k : ℝ) (z : ℝ × ℝ) := ext k true z ^ 2 - ext k false z ^ 2
def slope (k : ℝ) (a : ℂ) (z : ℝ × ℝ) :=
  Bulk.cross (Dyson.leg k true) (Dyson.leg k true) a z.1 -
    Bulk.cross (Dyson.leg k false) (Dyson.leg k false) a z.1
lemma small_leg (k : ℝ) (b : Bool) : rank 2 (fun z => ext k b z - extNorm k) :=
  lift (Trace.leg k b).jet
lemma small_sp (k : ℝ) (b : Bool) : rank 2 (sp k b) :=
  lift (F := (Trace.speed k b).f) (by simpa using (Trace.speed k b).jet)
lemma reg_direct (k : ℝ) :
    jet (direct k) (2*extNorm k*legCoef k) := by
  have m (b : Bool) := (small_leg k b).mul (small_leg k b)
  apply (((m true).sub (m false)).add ((leg_jet k).scale (2*extNorm k))).same
  filter_upwards with x
  simp only [direct,ext]
  ring
lemma reg_slope (k : ℝ) (a : ℂ) : jet (slope k a) 0 := by
  have s (b : Bool) := (small_sp k b).mul (small_sp k b)
  have f := ((reg_direct k : rank 4 _).weaken (m:=2) (by decide)).add
    (((power 3).scale (2*extNorm k*legCoef k)).weaken (m:=2) (by decide))
  apply (((s false).sub (s true)).sub (((power 2).mul f).scale a)).same
  filter_upwards with x
  simp only [sp,Trace.speed,vel,slope,Bulk.cross,InIn.contraction,ext,direct]
  ring

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q y b : Bool) {a : ℝ}
def con (ha : a<0) (z : ℝ × ℝ) := (Trace.packet p hj q y ha).atSK b z.2 z.1
def mixed (ha : a<0) (z : ℝ × ℝ) :=
  sp (mag j) true z * con p hj q y true ha z -
  sp (mag j) false z * con p hj q y false ha z
def coef (k : ℝ) :=
  speedCoef k * (srcCoef p q y * weight (Split.freq p q) p.m 1 (if y then 0 else extNorm k))

lemma reg_mixed (ha : a<0) : jet (mixed p hj q y ha) (coef p q y (mag j)) := by
  let L := (vacuumAt p hj).kernel
  have hm := (Action.mu_pos p.principal).ne'
  let l := Split.freq p q
  let B := srcCoef p q y
  let U := Trace.input (mag j) y true
  let V := Trace.input (mag j) y false
  have g : rank 2 (fun z => con p hj q y true ha z - con p hj q y false ha z) :=
    packet_diff L hm ha l B U V
  let N := B * weight l p.m 1 (if y then 0 else extNorm (mag j))
  have r : rank 1 (fun z => con p hj q y true ha z - N) :=
    edge L hm ha l B U V
  have m : rank 4 (fun z => sp (mag j) true z - sp (mag j) false z - speedCoef (mag j)*(z.1:ℂ)^3) :=
    speed_jet (mag j)
  have d := (m.weaken (m:=3) (by decide)).add ((power 3).scale (speedCoef (mag j)))
  apply (((d.mul r).add (m.scale N)).add ((small_sp (mag j) false).mul g)).same
  filter_upwards with z
  change _ = mixed p hj q y ha z - speedCoef (mag j) * N * (z.1:ℂ)^3
  simp only [mixed]
  ring
end MWZ.Strip
