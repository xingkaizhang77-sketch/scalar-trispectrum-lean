module
public import MWZ.FieldPacket
/-! Exactly constant extra light leg at the later end, and its particular
mixed mode. No exchange of the hard-time integrals and the ratio limit
is made in this file. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000


def factor (C : ℂ) := -I*C/(p.Λ:ℂ)
def staticMix (X C : ℂ) := factor p C * conj p.BG * X

lemma constant_solution (k : ℝ) (C : ℂ) (x : ℝ) :
    (SoftRetarded.particular k p.l p.m (srcCoef p true false) C).f x =
      staticMix p (Bulk.power (ix p.l) x) C := by
  simp [SoftRetarded.particular,SoftRetarded.localTerm,SoftRetarded.weight,
    srcCoef,Window.charge,staticMix,factor,Model.BG,χ,ix,map_ofNat]
  ring

def inserted (k : ℝ) (C : ℂ) (y b : Bool) : Wave := fun x =>
  let X := Bulk.power (ix p.l) x
  let U := Dyson.leg k b
  if y then
    Action.cubic p.c p.α p.Λ p.l 0 0 p.BG (conj p.BG) 0 (vel U.v x) 0 1
      (staticMix p X C)
  else 2*C*U.f x*Action.cubic p.c p.α p.Λ p.l X 0 p.BG (conj p.BG) 1 0 0 1 0

lemma inserted_eq (k : ℝ) (C : ℂ) (y b : Bool) (x : ℝ) :
    inserted p k C y b x = factor p C * Split.source p k true y b x := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  cases y <;> simp [inserted,staticMix,factor,Action.cubic,Split.source,Split.freq,
    srcCoef,Window.charge] <;> field_simp
  ring_nf
  simp [I_sq]

variable {j : Vec} (hj : 0<mag j) (w : Cutoffs) (b : Bool)

def propagated (C : ℂ) (y : Bool) (x : ℝ) :=
  Dyson.insertion w (vacuumAt p hj) b true x (inserted p (mag j) C y true) -
    Dyson.insertion w (vacuumAt p hj) b false x (inserted p (mag j) C y false)

lemma through_mix (C : ℂ) (y : Bool) {x : ℝ} (hx : x ∈ Icc w.a w.b) :
    propagated p hj w b C y x = factor p C * (hard w p hj true y b).f x := by
  have h (a : Bool) :
      Dyson.insertion w (vacuumAt p hj) b a x (inserted p (mag j) C y a) =
        factor p C * Dyson.insertion w (vacuumAt p hj) b a x (Split.source p (mag j) true y a) := by
    unfold Dyson.insertion
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [inserted_eq]
    ring
  rw [propagated,h,h,← mul_sub]
  have d := Dyson.contour_solve w (vacuumAt p hj) 0 hx (regular p (mag j) true y true)
    (regular p (mag j) true y false)
  exact congrArg (factor p C * ·) (by cases b; exact d.2; exact d.1)

def later (X K V Q S G : ℂ) :=
  2*Action.cubic p.c p.α p.Λ p.l X 0 p.BG (conj p.BG) K V Q S G

def changed (X K V Q S D C : ℂ) :=
  6*C*K^2*Action.quartic p.c p.α p.Λ X 0 1 0 S 0 +
  2*Action.quartic p.c p.α p.Λ 0 0 0 Q S (staticMix p X C) +
  2*Action.cubic p.c p.α p.Λ p.l 0 0 p.BG (conj p.BG) 0 V 0 S D

theorem insert_later (C X K V Q S : ℂ) {x : ℝ} (hx : x ∈ Icc w.a w.b) :
    changed p X K V Q S
      (propagated p hj w b C false x + propagated p hj w b C true x) C =
    factor p C * later p X K V Q S
      ((hard w p hj true false b).f x + (hard w p hj true true b).f x) := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  rw [through_mix p hj w b C false hx,through_mix p hj w b C true hx]
  unfold changed later Action.cubic Action.quartic staticMix factor
  field_simp
  ring

theorem two_choices (k v : ℝ) (late : ℂ) :
    2 * Arm.homogeneous p k false (-v) * (factor p (extNorm k) * late) =
      shiftAt p k v * late := by
  unfold factor shiftAt
  ring

end MWZ.Fields
