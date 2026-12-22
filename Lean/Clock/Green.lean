module
public import Clock.Base

/-! Mixed propagator reduction on a finite interval away from η=0.
z=Δ, z(3−z)=M_eff². At equal hard momenta the two k² terms cancel.
S is the late-time power, K the external line and G the mixed propagator. -/
open Set MeasureTheory
@[expose] public noncomputable section
namespace Clock

structure Modes (a b : ℝ) (z k : ℂ) (S K K' G G' F : Wave) : Prop where
  away : ∀ x ∈ uIcc a b, (x:ℂ) ≠ 0
  soft : ∀ x ∈ uIcc a b, HasDerivAt S (z*S x/x) x
  light : ∀ x ∈ uIcc a b, HasDerivAt K (K' x) x
  heavy : ∀ x ∈ uIcc a b, HasDerivAt G (G' x) x
  free : ∀ x ∈ uIcc a b, HasDerivAt K' ((2*x*K' x-(k*x)^2*K x)/(x:ℂ)^2) x
  driven : ∀ x ∈ uIcc a b, HasDerivAt G'
    ((F x+2*x*G' x-((k*x)^2+z*(3-z))*G x)/(x:ℂ)^2) x
  source : ContinuousOn F (uIcc a b)

def flux (z : ℂ) (S K K' G G' : Wave) (x : ℝ) :=
  (G x*(z*S x/x*K x+S x*K' x)-G' x*S x*K x)/(x:ℂ)^2

def lhs (S K' G : Wave) (x : ℝ) := (-1/(x:ℂ))^3*S x*K' x*G x
def rhs (S K F : Wave) (x : ℝ) := (-1/(x:ℂ))^4*F x*S x*K x

lemma green {a b : ℝ} {z k : ℂ} {S K K' G G' F : Wave}
    (h : Modes a b z k S K K' G G' F) :
    (-2*z)*(∫ x in a..b, lhs S K' G x) = (∫ x in a..b, rhs S K F x) +
      (flux z S K K' G G' b - flux z S K K' G G' a) := by
  have dh : ∀ x ∈ uIcc a b, HasDerivAt (flux z S K K' G G')
      (-2*z*lhs S K' G x - rhs S K F x) x := by
    intro x hx
    have hn := h.away x hx
    have ds := h.soft x hx
    have dk := h.light x hx
    have dg := h.heavy x hx
    have dv := ((((ds.const_mul z).div (dreal x) hn).mul dk).add (ds.mul (h.free x hx)))
    have dw := (dg.mul dv).sub (((h.driven x hx).mul ds).mul dk)
    apply (dw.div ((dreal x).pow 2) (pow_ne_zero 2 hn)).congr_deriv
    simp only [lhs,rhs,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
    field_simp
    ring
  have cs : ContinuousOn S (uIcc a b) := fun x hx => (h.soft x hx).continuousAt.continuousWithinAt
  have ck : ContinuousOn K (uIcc a b) := fun x hx => (h.light x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn G (uIcc a b) := fun x hx => (h.heavy x hx).continuousAt.continuousWithinAt
  have cd : ContinuousOn K' (uIcc a b) := fun x hx => (h.free x hx).continuousAt.continuousWithinAt
  have ca : ContinuousOn (fun x : ℝ => -1/(x:ℂ)) (uIcc a b) :=
    continuousOn_const.div Complex.continuous_ofReal.continuousOn h.away
  have il : IntervalIntegrable (lhs S K' G) volume a b :=
    ((((ca.pow 3).mul cs).mul cd).mul cg).intervalIntegrable
  have ir : IntervalIntegrable (rhs S K F) volume a b :=
    ((((ca.pow 4).mul h.source).mul cs).mul ck).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dh ((il.const_mul (-2*z)).sub ir)
  rw [intervalIntegral.integral_sub (il.const_mul _) ir, intervalIntegral.integral_const_mul] at e
  rw [← e]
  ring
end Clock
