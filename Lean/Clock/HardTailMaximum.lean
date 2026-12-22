module
public import PhyslibAlpha.Mathematics.Analysis.TransportEstimate
public import Clock.HardTailODE
/-! A first-order estimate for the hard-energy equation. At its degenerate
endpoint the transport coefficient vanishes and the real part is positive. -/
open Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
/-- A uniform estimate for a complex transport equation, independent of
the size of the imaginary part of the multiplier. -/
theorem control {r a c C : ℝ} {P : ℝ → ℝ} {V f : Wave}
    (ha : r ≤ a) (hc : 0 < c) (hp : P r = 0)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re ∧
      ‖(P x:ℂ)*deriv f x + V x*f x‖ ≤ C) :
    c*‖f a‖ ≤ C := by
  exact TransportEstimate.control (P := P) (V := V) (f := f) ha hc hp hf hg

end Clock.Bulk.Energy
