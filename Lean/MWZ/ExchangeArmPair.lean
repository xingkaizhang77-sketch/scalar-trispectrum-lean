module
public import MWZ.ExchangeArmFP
public import MWZ.ExchangeAbelTerminal
/-! Match the normalized, undifferentiated squeezed pair to its
Mellin value before reattaching the two soft frequency branches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeDirect
variable {p : Model} {P : Bool → Wave} {v R e : ℝ}
    (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (hv : v^2=p.m^2)

def test (p : Model) (R v : ℝ) (a : Bool) (t : ℝ) :=
  (-1/(t:ℂ))^4 * Bulk.power (ix p.l) t * Bulk.power (Δ v) t *
    ((Dyson.leg R a).f t * (Dyson.leg R a).f t)

def measure (p : Model) (R v : ℝ) (t : ℝ) :=
  Triad.factor p v * (test p R v false t - test p R v true t)

def directValue (p : Model) (R v : ℝ) :=
  Triad.factor p v / (4*(R:ℂ)^6) * SK.PairFlux.contact (p.l+v) R

lemma test_cont (p : Model) (R v : ℝ) (a : Bool) : Reg (test p R v a) := by
  have i (u : ℂ) : Reg (Bulk.power u) := fun _ h =>
    (power_deriv _ _ h).continuousAt.continuousWithinAt
  exact (((Triad.metric 4).mul (i _)).mul (i _)).mul ((Dyson.leg R a).cf.mul (Dyson.leg R a).cf)

lemma measure_eq (p : Model) (R v e x : ℝ) :
    InIn.damping e (-x) * measure p R v x =
      two p false R R e x * Attach.wave p v x + two p true R R e x * Attach.wave p v x := by
  simp only [measure,test,two,subtracted,Attach.wave,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring

include hR hv in
theorem evaluates :
    SK.Reads (fun w => ∫ t in w.a..w.b, measure p R v t) (directValue p R v) := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  let V := BD.Schlafli.vacuum hR n
  apply SK.reads_window ((SK.PairFlux.read_direct p.l V).scale (Triad.factor p v / (4*(R:ℂ)^6)))
  intro w _
  have d (a : Bool) : IntervalIntegrable (test p R v a) volume w.a w.b :=
    ((test_cont p R v a).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable
  simp only [measure,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (d false) (d true),
    SK.PairFlux.stripped,Pi.smul_apply,smul_eq_mul,SK.PairFlux.pair]
  rw [← mul_assoc,div_mul_cancel₀ _ (by simp [hR.ne'])]
  rfl

include hp ha hR hv in
theorem abel_pair :
    Tendsto (fun e => projected p R v e false + projected p R v e true)
      pos0 (𝓝 (directValue p R v)) := by
  obtain ⟨_,_,j,b⟩ := evaluates hR hv
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have h (a : Bool) := (directC (r:=R) (y:=R) hp ha hv a (mem_Ioi.mp he)).2.1 v
  have f : Reg (measure p R v) := continuousOn_const.mul ((test_cont p R v false).sub
    (test_cont p R v true))
  have t : IntegrableOn (fun x => InIn.damping e (-x)*measure p R v x) (Iio 0) := by
    simp only [measure_eq]
    exact (h false).add (h true)
  have k := from_window f t
  simp only [measure_eq,integral_add (h false) (h true)] at k
  exact tendsto_nhds_unique (j e he) k

end MWZ.ExchangeArm
