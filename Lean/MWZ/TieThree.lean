module
public import MWZ.TieSlice
public import MWZ.TieSurface
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The only terms transferred between the ordered graph and the independent products are the same direct powers at the same endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q a : Bool) (v : ℝ)
  {b c t : ℝ} (hb : b<0)

def triple (k l : Vec) (b t : ℝ) :=
  ∑ z : Option Bool, interval v a (Split.direct p k l q z) b t

def residue3 (k l : Vec) (b t : ℝ) :=
  triple p q a v k l b t + ctAt v a p q l (-b) - ctAt v a p q l (-t)

lemma three_eq (k l : Vec) (hb : b<0) (ht : t<0) :
    triple p q a v k l b t = triplet (restrictTo t b ht hb) p k l q a v := by
  simp only [triple,Fintype.sum_option,Fintype.sum_bool,interval_eq _ _ _ ht hb,triplet]
  abel

lemma charge (l : Vec) (t : ℝ) :
    MWZ.sign a * ctAt v a p q l (-t) = Trace.simple p (mag l) q v t := by
  cases a <;> simp only [ctAt,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false,Trace.simple,Trace.endPower,Flux.oscill] <;> ring

include hl eq in
lemma residue_eq (hb : b<0) (h : t≤b) :
    residue3 p q a v k l b t =
      MWZ.sign a * (I * (plainCoef p * Trace.contactRem p l q a v (t,b) +
        gradCoef p q * Trace.gradRem p k l q a v (t,b))) := by
  let W := restrictTo t b (h.trans_lt hb) hb
  have z := Trace.simple_eq W p hl q a eq h v
  dsimp only [W,restrictTo] at z
  have sq : MWZ.sign a * MWZ.sign a = 1 := by cases a <;> simp [MWZ.sign]
  apply mul_left_cancel₀ (show MWZ.sign a ≠ 0 by cases a <;> simp [MWZ.sign])
  rw [residue3,three_eq p q a v k l hb (h.trans_lt hb),mul_sub,mul_add,charge,charge,← mul_assoc _ (MWZ.sign a),sq,one_mul]
  unfold restrictTo
  linear_combination z

include hl eq in
lemma add_three (hb : b<0) (hc : t≤c) (g : c≤b) :
    residue3 p q a v k l b t =
      residue3 p q a v k l c t + residue3 p q a v k l b c := by
  let U := restrictTo t c (hc.trans g |>.trans_lt hb) (g.trans_lt hb)
  let V := restrictTo c b (g.trans_lt hb) hb
  let X := restrictTo t b ((hc.trans g).trans_lt hb) hb
  let f := Dyson.leg (mag l) a
  have r (F : Wave) (w : Bulk.Reg F) :
      (X.window (freq p q) v).avg F = (U.window (freq p q) v).avg F + (V.window (freq p q) v).avg F :=
    (intervalIntegral.integral_add_adjacent_intervals ((U.window (freq p q) v).int w)
      ((V.window (freq p q) v).int w)).symm
  have j : triplet X p k l q a v = triplet U p k l q a v + triplet V p k l q a v := by
    rw [direct_three _ p (show X.a ≤ X.b from hc.trans g) hl eq,
      direct_three _ p (show U.a ≤ U.b from hc) hl eq,
      direct_three _ p (show V.a ≤ V.b from g) hl eq]
    simp only [contact,gradient]
    rw [r _ (f.cf.mul f.cf),r _ (ccross f f (scalar k l))]
    ring
  simp only [residue3,three_eq p q a v k l hb ((hc.trans g).trans_lt hb),
    three_eq p q a v k l hb (g.trans_lt hb),three_eq p q a v k l (g.trans_lt hb) ((hc.trans g).trans_lt hb)]
  linear_combination j


lemma ct_meas (l : Vec) : StronglyMeasurable (fun t => ctAt v a p q l (-t)) := by
  apply Measurable.stronglyMeasurable
  unfold ctAt
  fun_prop

include hl eq in
lemma res_meas (hb : b<0) : StronglyMeasurable (residue3 p q a v k l b) := by
  have g (x : Option Bool) := interval_meas (fun w => direct_reg w p k l q x)
    (direct_growth p hl (eq.symm ▸ hl) q x) v a hb
  convert
    (((g none).add ((g (some true)).add (g (some false)))).add
      (stronglyMeasurable_const (b:=ctAt v a p q l (-b)))).sub (ct_meas p q a v l) using 1
  funext t
  simp only [residue3,triple,Fintype.sum_option,Fintype.sum_bool,Pi.sub_apply,Pi.add_apply]




end MWZ.Tie

