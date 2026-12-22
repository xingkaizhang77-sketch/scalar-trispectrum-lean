module
public import MWZ.ExchangeSqueezedPathMixRead

/-! SK differences in the fixed hard-pair Green identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad

def source (p : Model) (R : ℝ) (a : Bool) (t : ℝ) :=
  (-I)* (Bulk.power (ix p.l) t * (Dyson.leg R a).f t) +
    (-2*Attach.d p * p.l * Attach.bg p) * (Bulk.power (ix p.l) t * vel (Dyson.leg R a).v t)

def W (p : Model) (R v t : ℝ) :=
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg R true).f (source p R true) t -
  Clock.rhs (Bulk.power (Δ v)) (Dyson.leg R false).f (source p R false) t

def G (p : Model) (P : Bool → Wave) (R : ℝ) (a : Bool) (t : ℝ) :=
  conj (SoftRetarded.rescale R p.l (P (!a)) t)

def Xone (p : Model) (P : Bool → Wave) (R v : ℝ) (a : Bool) (t : ℝ) :=
  Bulk.power (Δ v) t / (t:ℂ)^3 * (Dyson.leg R a).f t * G p P R a t

def Lone (p : Model) (P : Bool → Wave) (R v : ℝ) (a : Bool) :=
  Clock.lhs (Bulk.power (Δ v)) (Dyson.leg R a).v (G p P R a)

def X (p : Model) (P : Bool → Wave) (R v t : ℝ) :=
  Xone p P R v true t - Xone p P R v false t

def L (p : Model) (P : Bool → Wave) (R v t : ℝ) :=
  Lone p P R v true t - Lone p P R v false t

def D (e t : ℝ) := InIn.damping e (-t)

def D' (e t : ℝ) := -(e:ℂ)^2 * (t:ℂ) * exp (e*t)

def defect (z : ℂ) (U Y : Wave) (e t : ℝ) :=
  D' e t * ((2*z-1+↑e*t)*U t - 2*t*Y t)

end MWZ.ExchangeSqueezed
