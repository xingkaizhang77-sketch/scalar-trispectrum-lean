module
public import MWZ.ExchangeMixGreenDE

/-! Green's formula on the open half-axis. The modified flux absorbs
the derivative of the regulator.  Only undifferentiated hard responses
remain in its derivative. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel (Equation)

variable {p : Model} {P : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (hv : v^2=p.m^2)

def J (p : Model) (P : Bool → Wave) (R v : ℝ) (a : Bool) (V : Wave) :=
  Clock.flux (Δ v) (Bulk.power (Δ v)) (Dyson.leg R a).f (Dyson.leg R a).v (G p P R a) V
def Q (p : Model) (R v : ℝ) (a : Bool) :=
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg R a).f (source p R a)

set_option maxHeartbeats 700000 in
lemma one_flux (d : Equation R (Δ v) (G p P R a) V (source p R a)) (hx : x<0) :
    HasDerivAt (J p P R v a V) (-2*Δ v*Lone p P R v a x - Q p R v a x) x ∧
    HasDerivAt (Xone p P R v a)
      (((2*Δ v-3)*Xone p P R v a x - 2*x*Lone p P R v a x - J p P R v a V x)/x) x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  have ds := power_deriv (Δ v) x hx
  have dk := (Dyson.leg R a).free.d x hx
  have dg := d.first x hx
  constructor
  · have f := (Dyson.leg R a).free.dd x hx
    change HasDerivAt (Dyson.leg R a).v ((2*x*(Dyson.leg R a).v x - potential R 0 x *
      (Dyson.leg R a).f x)/(x:ℂ)^2) x at f
    have dv := ((((ds.const_mul (Δ v)).div (dreal x) hn).mul dk).add (ds.mul f))
    have dw := (dg.mul dv).sub (((d.second x hx).mul ds).mul dk)
    apply (dw.div ((dreal x).pow 2) (pow_ne_zero 2 hn)).congr_deriv
    simp only [Lone,Q,lhs,rhs,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply,potential]
    field_simp
    ring
  · apply (((ds.div ((dreal x).pow 3) (pow_ne_zero 3 hn)).mul dk).mul dg).congr_deriv
    simp only [Xone,Lone,lhs,J,flux,Pi.mul_apply,Pi.div_apply,Pi.pow_apply]
    field_simp
    ring

def adjusted (e : ℝ) (U T : Wave) (t : ℝ) :=
  D e t * T t + (t:ℂ) * D' e t * U t

def weighted (z : ℂ) (U Y F : Wave) (e t : ℝ) :=
  -2*z*(D e t * Y t) - D e t * F t + defect z U Y e t

def companion (z : ℂ) (U Y : Wave) (e t : ℝ) :=
  (2*z-3)*(D e t * U t) - 2*t*(D e t * Y t) + 2*t*D' e t*U t

lemma dD (e x : ℝ) : HasDerivAt (D e) (D' e x) x := by
  apply ((damping_deriv e (-x)).scomp x (hasDerivAt_id' x).neg).congr_deriv
  simp [D',InIn.weightAt]

lemma dE (e x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)*D' e t) ((2+↑e*x)*D' e x) x := by
  have h := dreal x
  apply (h.mul ((h.const_mul (-(e:ℂ)^2)).mul ((h.const_mul (e:ℂ)).cexp))).congr_deriv
  simp only [D',Pi.mul_apply]
  ring

lemma regulator {z : ℂ} {U T Y F : Wave} (e : ℝ) (hx : x<0)
    (r : HasDerivAt T (-2*z*Y x-F x) x)
    (s : HasDerivAt U (((2*z-3)*U x-2*x*Y x-T x)/x) x) :
    HasDerivAt (adjusted e U T) (weighted z U Y F e x) x ∧
    HasDerivAt (fun t => D e t * U t)
      ((companion z U Y e x - adjusted e U T x)/x) x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  constructor
  · apply (((dD e x).mul r).add ((dE e x).mul s)).congr_deriv
    simp only [weighted,defect]
    field_simp
    ring
  · apply ((dD e x).mul s).congr_deriv
    unfold companion adjusted
    field_simp
    ring

include hp ha hR hv in
theorem sk_flux (e : ℝ) :
    ∃ A : Wave, ∀ t : ℝ, t<0 →
      HasDerivAt A (weighted (Δ v) (X p P R v) (L p P R v) (W p R v) e t) t ∧
      HasDerivAt (fun x => D e x * X p P R v x)
        ((companion (Δ v) (X p P R v) (L p P R v) e t - A t)/t) t := by
  obtain ⟨V,d⟩ := mixed_DE hp ha hR hv true
  obtain ⟨U,k⟩ := mixed_DE hp ha hR hv false
  refine ⟨adjusted e (X p P R v) (J p P R v true V - J p P R v false U),?_⟩
  intro x hx
  obtain ⟨l,m⟩ := one_flux d hx
  obtain ⟨u,w⟩ := one_flux k hx
  apply regulator e hx
  · apply (l.sub u).congr_deriv
    unfold L
    change _ = _ - (Q p R v true x - Q p R v false x)
    ring
  · apply (m.sub w).congr_deriv
    simp only [X,L,Pi.sub_apply]
    ring

end MWZ.ExchangeSqueezed
