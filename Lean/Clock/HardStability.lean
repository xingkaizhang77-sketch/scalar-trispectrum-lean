module
public import Clock.HardTailResponse
/-! Stability of the regular hard-line solution under uniform convergence
of the contact and boundary data at fixed frequency. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn

def Stable (r a : ℝ) (F : ℝ → ℝ → Wave) (G : Wave) : Prop :=
  ∃ J : ℝ → Wave, (∀ e : ℝ, 0 < e → TendstoUniformlyOn (F e) (J e) (𝓝[>] 0) (Icc r a)) ∧
    TendstoUniformlyOn J G (𝓝[>] 0) (Icc r a)

def operator (m r n : ℝ) (f : Wave) (x : ℝ) :=
  P r x*deriv f x + (2*(x:ℂ)^2*Δ (-(n*m))-((x:ℂ)^2-r^2))*f x

def source (w r n : ℝ) (B : ℂ) (x : ℝ) :=
  -I*B*((x:ℂ)+r)^(-s (n*w))*(1/s (n*w)+A r x)

def Closure (m r a n : ℝ) (F : Wave) (X : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Wave, ‖f a - X‖ ≤ ε ∧
    ∀ x ∈ Icc r a, DifferentiableAt ℝ f x ∧ ‖operator m r n f x - F x‖ ≤ ε

end Clock.Bulk.Energy
