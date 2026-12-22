module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace Clock
open Complex
abbrev Wave := ℝ → ℂ
def ix (x : ℝ) : ℂ := x * I
def Δ (y : ℝ) : ℂ := 3/2 + ix y
def s (w : ℝ) : ℂ := ix w - 3/2
lemma dreal (x : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
  simpa using (hasDerivAt_id' x).ofReal_comp
lemma delta_ne (y : ℝ) : Δ y ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num [Δ, ix] at this
lemma s_ne (w : ℝ) : s w ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num [s, ix] at this
end Clock
