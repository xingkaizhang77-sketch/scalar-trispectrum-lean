module
public import MWZ.ExchangeMixGreenDefs
public import MWZ.ExchangeGradientPair

/-! Both insertions on the right-hand side of the fixed-R Green
identity, with the opposite SK branches combined at finite times. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeArm MWZ.ExchangeLate
open SK.PairFlux

def insertionW (p : Model) (R v : ℝ) (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^4 * Bulk.power (ix p.l) x * Bulk.power (Δ v) x *
    vel (dp (Dyson.leg R a) (Dyson.leg R a)) x

def rawW (p : Model) (R v : ℝ) :=
  I / (4*(R:ℂ)^6) * contact (p.l+v) R +
  (Attach.d p * p.l * Attach.bg p / (4*(R:ℂ)^6)) *
    move (Δ v) (ix p.l) (contact (p.l+v) R)

variable {p : Model} {R v e : ℝ}

lemma W_split (p : Model) (R v x : ℝ) :
    W p R v x = I * (test p R v false x - test p R v true x) +
      (Attach.d p * p.l * Attach.bg p) * (insertionW p R v false x - insertionW p R v true x) := by
  simp only [W,ExchangeArm.test,insertionW,source,Clock.rhs,vel,dp,InIn.dprod]
  ring

lemma insertion_reg (p : Model) (R v : ℝ) (a : Bool) : Bulk.Reg (insertionW p R v a) :=
  (((Triad.metric 4).mul (regPow _)).mul (regPow _)).mul
    (continuous_ofReal.continuousOn.neg.mul (cdp _ _))

lemma W_reg (p : Model) (R v : ℝ) : Bulk.Reg (W p R v) := by
  simp_rw [show W p R v = _ from funext (W_split p R v)]
  exact (continuousOn_const.mul ((test_cont p R v false).sub (test_cont p R v true))).add
    (continuousOn_const.mul ((insertion_reg p R v false).sub (insertion_reg p R v true)))

theorem W_eval (hR : 0<R) (hv : v^2=p.m^2) :
    SK.Reads (fun c => ∫ x in c.a..c.b, W p R v x) (rawW p R v) := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  let V := BD.Schlafli.vacuum hR n
  apply SK.reads_window (((read_direct p.l V).scale (I / (4*(R:ℂ)^6))).add
    ((read_insertion p.l V).scale (Attach.d p * p.l * Attach.bg p / (4*(R:ℂ)^6))))
  intro c _
  have d (a : Bool) : IntervalIntegrable (test p R v a) volume c.a c.b :=
    ((test_cont p R v a).mono (InIn.negInterval c.ha c.hb)).intervalIntegrable
  have j (a : Bool) : IntervalIntegrable (insertionW p R v a) volume c.a c.b :=
    ((insertion_reg p R v a).mono (InIn.negInterval c.ha c.hb)).intervalIntegrable
  have t := ((d false).sub (d true)).const_mul I
  have u := ((j false).sub (j true)).const_mul (Attach.d p * p.l * Attach.bg p)
  have z : (4*(R:ℂ)^6) ≠ 0 := by simp [hR.ne']
  simp only [W_split,intervalIntegral.integral_add t u,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (d false) (d true),intervalIntegral.integral_sub (j false) (j true),
    stripped,Pi.add_apply,Pi.smul_apply,smul_eq_mul,SK.PairFlux.pair]
  rw [← mul_assoc,div_mul_cancel₀ _ z,← mul_assoc,div_mul_cancel₀ _ z]
  rfl

lemma raw_eq_mix (p : Model) (R v : ℝ) :
    2 * Bulk.cubic (Attach.d p) p.l * Triad.factor p v / (-2 * Δ v) * rawW p R v =
    mixValue p R v := by
  simp only [rawW,mixValue,directValue,Clock.M,Clock.N,Bulk.cubic,Clock.phase_sq,Bulk.move]
  unfold ix
  ring

end MWZ.ExchangeSqueezed
