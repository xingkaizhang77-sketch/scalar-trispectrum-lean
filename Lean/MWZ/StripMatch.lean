module
public import MWZ.StripIntegral
/-! Match the normalized cubic primitives with the exact ordered branch difference. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

lemma area_sub (v : ℝ) {F G : Row} (hF : regular F) (hG : regular G)
    {z : ℝ × ℝ} (h : z.1<0 ∧ z.2<0) :
    area v F z - area v G z = area v (fun r => F r - G r) z := by
  rw [area,area,area,← intervalIntegral.integral_sub (integrand v hF h) (integrand v hG h)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [density,mul_sub,sub_div]

lemma rem_sub (v l : ℝ) (N : ℂ) {F G : Wave} (hF : Reg F) (hG : Reg G)
    {z : ℝ × ℝ} (h : z.1<0 ∧ z.2<0) :
    Trace.rem l v N F z - Trace.rem l v N G z =
      area (v+l) (fun x => F x.1 - G x.1) z := by
  have eq (U : Wave) : Trace.rem l v N U z = area (v+l) (fun r => U r.1-N) z := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [density,product v l (mem_Iio.mp (negInterval h.1 h.2 ht)),mul_assoc]
  rw [eq F,eq G,area_sub _ (fun _ _ => hF.sub continuousOn_const)
    (fun _ _ => hG.sub continuousOn_const) h]
  simp only [sub_sub_sub_cancel_right]

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q y b : Bool) {a : ℝ}
lemma direct_regular (k : ℝ) : regular (direct k) :=
  fun _ _ => ((Dyson.leg k true).cf.pow 2).sub ((Dyson.leg k false).cf.pow 2)
lemma slope_regular (k : ℝ) (a : ℂ) : regular (slope k a) :=
  fun _ _ => (ccross _ _ _).sub (ccross _ _ _)
lemma both_regular (ha : a<0) :
    regular (fun z => sp (mag j) b z * con p hj q y b ha z) :=
  fun d _ => (Trace.speed _ b).reg.mul ((Trace.packet p hj q y ha).rat b d)
lemma mixed_regular (ha : a<0) : regular (mixed p hj q y ha) :=
  fun d hd => (both_regular p hj q y true ha d hd).sub (both_regular p hj q y false ha d hd)

variable (v : ℝ) {z : ℝ × ℝ} (h : z.1<0 ∧ z.2<0)
include h
set_option maxHeartbeats 500000 in
lemma direct_eq :
    Trace.contactRem p j q true v z - Trace.contactRem p j q false v z =
      area (v+Split.freq p q) (direct (mag j)) z := by
  let f := Dyson.leg (mag j)
  have r (b : Bool) : Reg ((f b).f * (f b).f) := (f b).cf.mul (f b).cf
  unfold Trace.contactRem
  rw [rem_sub v (Split.freq p q) (extNorm (mag j)^2) (r true) (r false) h]
  apply congrArg (fun F => area (v+Split.freq p q) F z)
  funext u
  simp only [Strip.direct,ext,sq,Pi.mul_apply,f]
lemma slope_eq :
    Trace.gradRem p i j q true v z - Trace.gradRem p i j q false v z =
      area (v+Split.freq p q) (slope (mag j) (scalar i j)) z :=
  rem_sub _ _ _ (ccross _ _ _) (ccross _ _ _) h

lemma exact_inner (ha : a<0) :
    Trace.inner p hj q y b ha v z = area (v+Split.freq p q)
      (fun r => sp (mag j) b r * con p hj q y b ha r) z := by
  rw [Trace.inner,dite_eq_left h,subIntegral,area]
  apply intervalIntegral.integral_congr
  intro t ht
  have u := mem_Iio.mp (negInterval h.1 h.2 ht)
  have n := ofReal_ne_zero.mpr u.ne
  unfold lhs
  rw [Trace.hard_eq p hj q y b ha h.2 u]
  simp only [density,product v _ u,sp,Trace.speed,vel,con]
  field_simp
lemma mixed_eq (ha : a<0) :
    Trace.inner p hj q y true ha v z - Trace.inner p hj q y false ha v z =
      area (v+Split.freq p q) (mixed p hj q y ha) z := by
  rw [exact_inner p hj q y true v h ha,exact_inner p hj q y false v h ha,
    area_sub _ (both_regular _ _ _ _ _ _) (both_regular _ _ _ _ _ _) h]
  rfl
end MWZ.Strip
