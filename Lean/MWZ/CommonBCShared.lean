module
public import MWZ.CommonBCExact
/-! Residual source when an additional hard mixing is cut on the
same final surface as the current and the outer hard interaction. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

def extra (p : Model) (t : ℝ) (i : Vec) (d b : Bool) (y : ℝ) :=
  if b=d then vel (Dyson.leg t b).v y * conj (External.pref p * rightMode p (!b) (mag i) y) else 0

def ExtraInside (p : Model) (k t : ℝ) (i : Vec) (a d : Bool) : Prop :=
  ExchangeCharged.Inside p a (fun _ => k) (fun b _ => extra p t i d b) 0

def ExtraGap (p : Model) (k t : ℝ) (i : Vec) (a d : Bool) (x : ℝ) :=
  IntegrableOn (gapWave (leftMode p a k) (extra p t i d a) (extra p t i d (!a))) (Ioc x 0)

end MWZ.CommonBC
