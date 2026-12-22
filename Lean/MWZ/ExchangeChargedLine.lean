module
public import MWZ.ExchangeChargedMode
public import MWZ.ExchangeBoxInnerWick
/-! The two fundamental fields on each SK branch in the normalization
of Clock.Bulk.forward and Clock.Bulk.backward. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window Clock.BD.Schlafli

def leftMode (p : Model) (a : Bool) (r x : ℝ) :=
  if a then BD.Schlafli.mode r p.m x else -(I * conj (BD.Schlafli.mode r p.m x))

def rightMode (p : Model) (a : Bool) (r x : ℝ) :=
  if a then I * conj (BD.Schlafli.mode r p.m x) else BD.Schlafli.mode r p.m x

end MWZ.ExchangeCharged
