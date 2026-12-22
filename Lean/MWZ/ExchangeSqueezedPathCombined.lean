module
public import MWZ.ExchangeMixGreenClose
public import MWZ.ExchangeGradientSum
public import MWZ.ExchangeSqueezedPathWhole
public import MWZ.ExchangeAbelDE

/-! Endpoint-complete squeezed readout.  The two placements of the
mixed hard leg are contracted at their own physical momenta.  The
outer-time switch is removed at nonzero soft momentum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeAbel

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R v : ℝ}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R)
  (c : Moving R i j s) (hv : v^2=p.m^2)

include h hp ha hR c
include hv in
theorem orderedMix :
    Terminal (integratedU p (f 0) i j s) v (mixValue p R v) := by
  obtain ⟨A,l,k⟩ := pair_reduction h hp ha hR c hv
  rw [← tendsto_nhds_unique l (fixedLimit hp ha hR hv)]
  exact k

theorem combined : ExchangeGradient.Combined p (f 0) i j s (integratedU p (f 0) i j s) R := by
  have a := prepared hp ha
  exact ExchangeGradient.combine ha hR
    (fun _ t => ExchangeArm.limitC h hp ha hR c t
      (fun b => ExchangeLate.two_whole hp ha a b hR hR c.scale c.swap.scale))
    (fun _ t => ExchangeGradient.physical h hp ha a hR c t)
    (fun _ t => orderedMix h hp ha hR c t)

end MWZ.ExchangeSqueezed
