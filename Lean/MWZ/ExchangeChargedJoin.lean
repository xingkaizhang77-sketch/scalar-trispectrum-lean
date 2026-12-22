module
public import MWZ.ExchangeChargedCost

/-! Restore the common finite inner window of Appendix B in the
two placements of (c), then use the same Green identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox MWZ.ExchangePinch Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ} {j : Vec}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom} {F : Bool → Wave} {w : Cutoffs}

def pin (p : Model) (r t : ℝ) (j : Vec) (V : Vacuum i v) (a : Bool) (w : Cutoffs) (x : ℝ) :=
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f (vel (Dyson.leg t a).v) x *
    (pref p * Attach.lineMix p V w a x - rawLimit p j a x)

def Change (p : Model) (r t : ℝ) (j : Vec) (V : Vacuum i v) :=
  ∀ a : Bool, SK.Reads (fun w => ∫ x in w.a..w.b, pin p r t j V a w x) 0

lemma pin_eq (p : Model) (V : Vacuum i v) (r t : ℝ) (j : Vec) (a : Bool) (w : Cutoffs) (x : ℝ) :
    pin p r t j V a w x =
    pref p * Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f (Attach.sourceC p V w t a) x -
    Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f (source p true r t j a) x := by
  simp only [pin,Clock.rhs,Attach.sourceC,Pi.mul_apply,source,ite_true]
  ring

lemma joined (hp : Physical p P) (ha : p.α≠0) (hv : v^2=p.m^2)
    (hr : 0<r) (ht : 0<t) (hj : 0<mag j)
    (V : Vacuum i v) (J : Vacuum r v)
    (l : ReferenceValue p true r t j v) (b : Change p r t j V) :
    SK.Reads (fun w => Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l^2) *
      Triangle.outerValue w J (Attach.sourceC p V w t true) (Attach.sourceC p V w t false))
      (Attach.norm p * limit p true r t j v) := by
  let C := cost p true v 1
  have d := (SK.Reads.add l ((b true).scale C)).add ((b false).scale (-C))
  rw [mul_zero,mul_zero,add_zero,add_zero] at d
  apply reads_window (d.scale (Attach.norm p))
  intro w hw
  have reg (a : Bool) : Reg (Attach.sourceC p V w t a) :=
    (cvel (Dyson.leg _ _).cv).mul (ExchangeSurface.line_reg ha hv V a w)
  have act := (product_bound_end hp true hr ht hj).1
  have g (a : Bool) := rightReg r v a (act a)
  have f (a : Bool) := rightReg r v a (reg a)
  have m (a : Bool) : Reg (pin p r t j V a w) := by
    apply ((continuousOn_const (c:=pref p) |>.mul (f a)).sub (g a)).congr
    exact fun x _ => pin_eq _ _ _ _ _ _ _ _
  have z : Reg (fun x => cost p true v (W r v (source p true r t j) x)) :=
    continuousOn_const.mul (((g true).sub (g false)).neg.div_const _)
  have l₁ := (z.mono (InIn.negInterval w.ha w.hb)).intervalIntegrable (μ:=volume)
  have l₂ (a) := ((m a).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable (μ:=volume)
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add l₁ ((l₂ true).const_mul C),
    ← intervalIntegral.integral_const_mul (-C),
    ← intervalIntegral.integral_add (l₁.add ((l₂ true).const_mul C)) ((l₂ false).const_mul (-C))]
  have z' : Attach.norm p * pref p * (ExchangePinch.factor p true * Triad.factor p v) =
      Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l^2) := by
    simp only [Attach.norm,pref,ExchangePinch.factor,cFactor,MWZ.sign,ite_true]
    have hn := ofReal_ne_zero.mpr ha
    have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
    field_simp
  rw [← z',mul_assoc (Attach.norm p * pref p),← window_cost p true J (Attach.nz hv) hw reg,
    mul_assoc (Attach.norm p) (pref p),← intervalIntegral.integral_const_mul (pref p)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [pin_eq,C,cost,W,Bulk.pinch]
  ring

end MWZ.ExchangeCharged
