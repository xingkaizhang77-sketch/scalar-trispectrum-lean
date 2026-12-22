module
public import MWZ.QuarticRemove
/-! Closed nonzero coefficient of the extra diagram, without auxiliary model parameters. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


open MWZ.FiniteCollapsed
variable (p : Model) (v : ℝ) {j : Vec}
def value (p : Model) (v : ℝ) :=
  Fields.shiftAt p 1 (-v) * (I * Moving.size 1 (p.l+v) *
    (2 * Complex.sinh (InIn.angle (p.l+v))) * (plainCoef p * Clock.J (p.l+v)))

lemma mirror (j : Vec) (a : Bool) :
    Branch.fixed (plain p) j true a v = Moving.out (plain p) j true a v := by
  simp [Branch.fixed,Branch.via,Moving.out,InIn.End.answer,Split.endpoint,
    multiplier,gradCoef,Window.charge,plain]
  ring

lemma closed (hj : mag j=1) : answer p j v = value p v := by
  unfold answer
  rw [mirror,mirror,← Moving.sumAt,Flux.y_eq,hj]
  simp [value,InIn.End.coeff,Split.endpoint,multiplier,gradCoef,Window.charge,
    plain,plainCoef,Split.freq]

lemma plain_ne (w : ℝ) (ha : p.α ≠ 0) :
    I * Moving.size 1 w * (2 * Complex.sinh (InIn.angle w)) * (plainCoef p * Clock.J w) ≠ 0 := by
  have t : Complex.sinh (InIn.angle w) ≠ 0 := by
    have m := (BD.hyper w).2
    intro x
    rw [x,map_zero] at m
    linarith [BD.ch_pos w]
  have y : Moving.size 1 w ≠ 0 := mul_ne_zero (by simp [extNorm])
    (cpow_ne_zero_iff.mpr (.inl (by norm_num)))
  have c : plainCoef p ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr ha))
    (pow_ne_zero _ (ofReal_ne_zero.mpr p.scale_pos.ne'))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero y) (mul_ne_zero two_ne_zero t))
    (mul_ne_zero c (Flux.j_ne w))

theorem survives (hl : 0<p.l) (ha : p.α ≠ 0) (hc : p.c ≠ 0) (b : Bool) :
    value p (index p.m (!b)) ≠ 0 := by
  have m := Triad.radial one_pos
  have r := Return.shift_ne p (m.trans_gt one_pos) hl b ha hc
  rw [m] at r
  unfold value
  rw [Flux.index_not,neg_neg]
  exact mul_ne_zero r (plain_ne p _ ha)

theorem vanishes (hc : p.c = 0) : value p v = 0 := by
  simp [value,Fields.shiftAt,unit,A,hc]
end MWZ.Quartic
