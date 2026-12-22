module
public import MWZ.ExchangeChargedRouting
/-! Exact weights with the physical charged propagator integrated at fixed x. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier

def bFactor (p : Model) (a : Bool) :=
  p.α/(p.Λ:ℂ)^3 * (I * MWZ.sign a * Bulk.cubic (Attach.d p) p.l)

def amplitude (p : Model) (c a : Bool) (r : ℝ) :=
  (if c then cFactor p a else bFactor p a) * (-(r:ℂ)^2 * extNorm r)

def weight (p : Model) (c a : Bool) (r h t : ℝ) (i : Vec) (e x : ℝ) :=
  damping e (-x) * (amplitude p c a r * (exp (speed a*r*x) *
    hard p h a (source p c h t i) x)) / (x:ℂ)^2

def reference (p : Model) (c a : Bool) (r t : ℝ) (i : Vec) (v : ℝ) :=
  coefficient p (origin (weight p c a r r t i)) v 0

def inner (p : Model) (c a : Bool) (h t : ℝ) (i : Vec) :=
  ∀ x : ℝ, x<0 →
    (∀ e, 0<e → IntegrableOn (fun y => damping e |y| * (vertex p h a x (source p c h t i) y /
      (y:ℂ)^4)) (Iic 0)) ∧
    Tendsto (read p h a x (source p c h t i)) pos0 (𝓝 (hard p h a (source p c h t i) x))

end MWZ.ExchangeCharged
