module
public import MWZ.CommonBCBase
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.FiniteCollapsed
def C (p : Model) : ℂ := -1/3 + 2*I*(1-(p.c:ℂ))*p.l*χ 1 p.l p.m
def z (p : Model) (u : Bool) := Δ (index p.m u) + ix (-p.l)
def mainTail (p : Model) (k : ℝ) (a : Bool) (b : ℝ) :=
 ∑ u : Bool, -((if a then 1 else I)*Split.amp k p.m a u*C p/z p u) * Bulk.power (z p u) b
end MWZ.CommonBC
