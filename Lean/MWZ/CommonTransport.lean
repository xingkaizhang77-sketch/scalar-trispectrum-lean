module
public import MWZ.CommonOuterChange
public import MWZ.CommonBCLayout
/-! Finite sums of separable defects at a common late surface.
Coefficients tend to zero. Each fixed shape has an analytic SK
continuation and is absolutely integrable with a positive switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC
abbrev Kernel := ℝ → ℝ → Wave
inductive Vanish : Kernel → Prop where
  | zero : Vanish (fun _ _ _ => 0)
  | atom {a : Bool} {r : ℝ} {A W : Wave} (z : Tendsto A future (𝓝 0))
      (l : Admits a r W) (n : r<0)
      (i : ∀ e : ℝ, 0<e → IntegrableOn (fun x => damping e (-x)*W x) (Iio 0)) :
      Vanish (fun e b x => A b * (damping e (-x)*W x))
  | add {F G : Kernel} (u : Vanish F) (v : Vanish G) : Vanish (fun e b x => F e b x + G e b x)
  | sub {F G : Kernel} (u : Vanish F) (v : Vanish G) : Vanish (fun e b x => F e b x - G e b x)
  | scale {F : Kernel} (u : Vanish F) {A : Wave} {z : ℂ} (t : Tendsto A future (𝓝 z)) :
      Vanish (fun e b x => A b * F e b x)
  | congr {F G : Kernel} (u : Vanish F) (h : ∀ e : ℝ, 0<e → ∀ b : ℝ, b<0 → ∀ x≤b, F e b x=G e b x) :
      Vanish G
end MWZ.CommonTransport
