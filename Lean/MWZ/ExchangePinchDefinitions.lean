module
public import MWZ.ExchangeChargedWeight
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window (Model Vec)
open MWZ.ExchangeCharged

def W (r v : ℝ) (F : Bool → Wave) (t : ℝ) :=
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r true).f (F true) t -
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r false).f (F false) t

def factor (p : Model) (c : Bool) := if c then cFactor p true else bFactor p true

def cost (p : Model) (c : Bool) (v : ℝ) (B : ℂ) :=
  factor p c * Triad.factor p v * Bulk.pinch (Δ v) B

end MWZ.ExchangePinch
