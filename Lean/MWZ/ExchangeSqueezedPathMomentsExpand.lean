module
public import MWZ.ExchangeSqueezedPathMoments

/-! Expand both direct vertices. The reference has no Fourier
frequency and is kept separate from the damped moments. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.Window (Model)
open Clock.Bulk.SoftRetarded

def scalarFactor (A B D : ℂ) (e x : ℝ) :=
  fourFactor A B D (-(e:ℂ)) x * exp (far A B D e * x) - 1

def expanded (l : ℝ) (N A B D : ℂ) (e x : ℝ) :=
  N * (scalarFactor A B D e x * Bulk.power (ix l) x / (x:ℂ)^4)

lemma factorize (A B D : ℂ) (e x : ℝ) :
    exp (far A B D e * x) =
     exp ((e:ℂ)*x) * (exp (-A*x) * exp (-B*x) * exp (-D*x)) := by
  rw [far,add_mul,neg_add,neg_add,add_mul,add_mul,exp_add,exp_add _ (-D * x),exp_add]

lemma hard_leg (a : Bool) (r x : ℝ) :
    (Dyson.leg r a).f x = monomial (grad a r) x * (extNorm r * exp (-(grad a r)*x)) := by
  simp only [Dyson.leg,Bulk.external,Bulk.light,plane,monomial,grad,mul_assoc,neg_mul]

lemma exact_two (p : Model) (a : Bool) (r y e : ℝ) :
    ExchangeDirect.two p a r y e =
      expanded p.l (-(MWZ.sign a)*ExchangeArm.norm₂ r y) (grad a r) (grad a y) (grad a 0) e := by
  funext x
  rw [ExchangeDirect.two,ExchangeDirect.subtracted,hard_leg,hard_leg,expanded,
    scalarFactor,factorize,show grad a 0 = 0 by simp [grad]]
  simp only [fourFactor,monomial,ExchangeArm.norm₂,InIn.damping,ofReal_neg,neg_mul,
    neg_zero,zero_mul,add_zero,exp_zero]
  ring

lemma exact_three (p : Model) (a : Bool) (r y z e : ℝ) :
    ExchangeDirect.three p a r y z e =
      expanded p.l (-(MWZ.sign a)*ExchangeDirect.N r y z) (grad a r) (grad a y) (grad a z) e := by
  funext x
  rw [ExchangeDirect.three,ExchangeDirect.subtracted,hard_leg,hard_leg,hard_leg,expanded,
    scalarFactor,factorize]
  simp only [fourFactor,monomial,ExchangeDirect.N,InIn.damping,ofReal_neg,neg_mul]
  ring

lemma simple (A B D z : ℂ) (e : ℝ) (U : Wave) (x : ℝ) :
    form A B D z e U x = scalarFactor A B D e x * Bulk.power z x * U x / (x:ℂ)^4 := by
  simp only [form,entry,pw,pow_zero,one_mul,zero_mul,exp_zero,mul_one,scalarFactor]
  ring

theorem weighted_error (l : ℝ) (N A B D : ℂ) (e : ℝ)
    {U : Wave} {r C : ℝ} (g : Growth U r C) (hr : r<3) (he : 0<(far A B D e).re) :
    (∫ x in Iic (-1:ℝ), expanded l N A B D e x * U x) = N * nested A B D (ix l) e U := by
  rw [← form_integral g (by simpa [ix] using hr : (ix l).re + r < 3) he,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by simp only [simple,expanded];ring)

theorem weighted_wave (p : Model) (v : ℝ) (N A B D : ℂ) (e : ℝ) (he : 0<(far A B D e).re) :
    (∫ x in Iic (-1:ℝ), expanded p.l N A B D e x * Attach.wave p v x) =
      (N*Triad.factor p v) * nested A B D (ix p.l+Δ v) e (fun _ => 1) := by
  have t : (ix p.l+Δ v).re + 0 < 3 := by norm_num [Δ,ix]
  rw [← form_integral low_const t he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  rw [simple,expanded,Attach.wave,Bulk.power,Bulk.power,Bulk.power,
    cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr (ExchangeAbel.neg hx)).ne')]
  ring

end MWZ.ExchangeLate
