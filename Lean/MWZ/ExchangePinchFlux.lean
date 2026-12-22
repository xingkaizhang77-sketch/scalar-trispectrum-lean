module
public import MWZ.ExchangePinchDE
public import MWZ.ExchangeMixGreenFlux
/-! The charged Green identity for a single external leg, with both SK branches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeAbel (Equation)

def Xone (p : Model) (F : Bool → Wave) (R v : ℝ) (a : Bool) (t : ℝ) :=
  Bulk.power (Δ v) t / (t:ℂ)^3 * (Dyson.leg R a).f t * hard p R a F t

def Lone (p : Model) (F : Bool → Wave) (R v : ℝ) (a : Bool) :=
  Clock.lhs (Bulk.power (Δ v)) (Dyson.leg R a).v (hard p R a F)

def X (p : Model) (F : Bool → Wave) (R v t : ℝ) :=
  Xone p F R v true t - Xone p F R v false t

def L (p : Model) (F : Bool → Wave) (R v t : ℝ) :=
  Lone p F R v true t - Lone p F R v false t

def J (p : Model) (F : Bool → Wave) (R v : ℝ) (a : Bool) (V : Wave) :=
  Clock.flux (Δ v) (Bulk.power (Δ v)) (Dyson.leg R a).f (Dyson.leg R a).v (hard p R a F) V
def Q (F : Bool → Wave) (R v : ℝ) (a : Bool) :=
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg R a).f (F a)

set_option maxHeartbeats 700000 in
lemma one_flux (d : Equation R (Δ v) (hard p R a F) V (F a)) (hx : x<0) :
    HasDerivAt (J p F R v a V) (-2*Δ v*Lone p F R v a x - Q F R v a x) x ∧
    HasDerivAt (Xone p F R v a)
      (((2*Δ v-3)*Xone p F R v a x - 2*x*Lone p F R v a x - J p F R v a V x)/x) x := by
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

include s hv in
theorem sk_flux (e : ℝ) :
    ∃ A : Wave, ∀ t : ℝ, t<0 →
      HasDerivAt A (weighted (Δ v) (X p F R v) (L p F R v) (W R v F) e t) t ∧
      HasDerivAt (fun x => D e x * X p F R v x)
        ((companion (Δ v) (X p F R v) (L p F R v) e t - A t)/t) t := by
  obtain ⟨V,d⟩ := s.eqn true hv
  obtain ⟨U,k⟩ := s.eqn false hv
  refine ⟨adjusted e (X p F R v) (J p F R v true V - J p F R v false U),?_⟩
  intro x hx
  obtain ⟨l,m⟩ := one_flux d hx
  obtain ⟨u,w⟩ := one_flux k hx
  apply regulator e hx
  · apply (l.sub u).congr_deriv
    unfold L
    change _ = _ - (Q F R v true x - Q F R v false x)
    ring
  · apply (m.sub w).congr_deriv
    simp only [X,L,Pi.sub_apply]
    ring

end MWZ.ExchangePinch
