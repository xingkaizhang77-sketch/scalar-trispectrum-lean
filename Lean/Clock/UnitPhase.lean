module
public import Clock.Base

/-! Unit phases and the leading phase on the positive imaginary axis. -/
open Complex
@[expose] public noncomputable section
namespace Clock

def unitPhase (z : ℂ) : ℂ := z / ↑‖z‖

def gammaAngle (x : ℝ) := x * Real.log x - x - Real.pi/4

lemma unitPhase_mul (z w : ℂ) : unitPhase (z*w) = unitPhase z * unitPhase w := by
  rw [unitPhase, norm_mul, ofReal_mul, unitPhase, unitPhase, div_mul_div_comm]

lemma unitPhase_div (z w : ℂ) : unitPhase (z/w) = unitPhase z / unitPhase w := by
  rw [unitPhase, norm_div, ofReal_div, unitPhase, unitPhase, div_div_div_comm]

end Clock
