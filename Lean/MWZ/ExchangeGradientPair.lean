module
public import MWZ.ExchangeGradientWick

/-! The two hard derivative terms are the SK derivative contraction at
equal hard momenta. This fixes the sign, overall weight and Mellin value
independently of the estimates on moving momenta. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeLate MWZ.ExchangeSqueezed

def result (p : Model) (R v : ℝ) :=
  (-coupling p * Triad.factor p v / (4*(R:ℂ)^6)) *
    Bulk.current (Δ v) (ix p.l) (SK.PairFlux.contact (p.l+v) R)

def plainDensity (p : Model) (R v : ℝ) (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^4 * Bulk.power (ix p.l) x * Bulk.power (Δ v) x * poly a R R (-(R:ℂ)^2) x

def density (p : Model) (R v x : ℝ) :=
  (-coupling p * Triad.factor p v) * (plainDensity p R v false x - plainDensity p R v true x)

variable {p : Model} {P : Bool → Wave} {R v e : ℝ}

lemma density_eq (p : Model) (R v x e : ℝ) :
    InIn.damping e (-x) * density p R v x =
      fixed p false R e x * Attach.wave p v x + fixed p true R e x * Attach.wave p v x := by
  simp only [fixed,hard_eq,density,Attach.wave,plainDensity,MWZ.sign,
    ite_true,Bool.false_eq_true,ite_false]
  ring

lemma regular (p : Model) (R v : ℝ) (a : Bool) : Reg (plainDensity p R v a) :=
  (((Triad.metric 4).mul (regPow _)).mul (regPow _)).mul (ccross _ _ _)

theorem reads_pair (hR : 0<R) (hv : v^2=p.m^2) :
    SK.Reads (fun w => ∫ x in w.a..w.b, density p R v x) (result p R v) := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  let V := BD.Schlafli.vacuum hR n
  apply SK.reads_window ((SK.PairFlux.read_contraction p.l V).scale
    (-coupling p * Triad.factor p v / (4*(R:ℂ)^6)))
  intro w _
  have d (a : Bool) : IntervalIntegrable (plainDensity p R v a) volume w.a w.b :=
    ((regular p R v a).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable
  simp only [density,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (d false) (d true),
    SK.PairFlux.stripped,Pi.smul_apply,smul_eq_mul,SK.PairFlux.pair]
  rw [← mul_assoc,div_mul_cancel₀ _ (by simp [hR.ne'])]
  rfl

variable {i j : ℝ → Vec}

def projected (p : Model) (i j : ℝ → Vec) (v q e : ℝ) :=
  eval (moving p false i j q e) (Attach.wave p v) +
  eval (moving p true i j q e) (Attach.wave p v)

theorem projected_value (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (hv : v^2=p.m^2)
    (g : ∀ a, Good p P a (moving p a i j) (fixed p a R)) :
    Reads (projected p i j v) (result p R v) := by
  obtain ⟨A,a,d⟩ := (g false).coeff v
  obtain ⟨B,b,f⟩ := (g true).coeff v
  obtain ⟨_,_,t,y⟩ := reads_pair hR hv
  have z : A+B = result p R v := by
    apply tendsto_nhds_unique (d.add f)
    apply y.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have h (a : Bool) := (ExchangeDirect.full hp ha hv a ((g a).fixed e he)).2.1 v
    have r : Reg (density p R v) :=
      continuousOn_const.mul ((regular p R v false).sub (regular p R v true))
    have w : IntegrableOn (fun x => InIn.damping e (-x)*density p R v x) (Iio 0) := by
      simp only [density_eq]
      exact (h false).add (h true)
    have u := ExchangeDirect.from_window r w
    simp only [density_eq,integral_add (h false) (h true)] at u
    exact tendsto_nhds_unique (t e he) u
  rw [← z]
  exact a.add b

end MWZ.ExchangeGradient
