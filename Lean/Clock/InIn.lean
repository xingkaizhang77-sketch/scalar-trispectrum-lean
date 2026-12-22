module
public import Clock.HardResponse
/-! The four in-in assignments prior to the clock projection.
Each term of the Wightman expansion has weights a,b in D_<, D_>.
The commutator is subtracted under the integral, before any limit. -/
open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def contour (p q : End) (R a b e x y : ℝ) :=
  sk a b (p.k I e x) (p.k (-I) e x) (conj (q.k (-I) e y)) (conj (q.k I e y)) (R*x < y)

def commutator (p q : End) (R a b e x y : ℝ) :=
  if R*x < y then ((b:ℂ)-a)*
    (p.k (-I) e x * conj (q.k I e y) - p.k I e x * conj (q.k (-I) e y)) else 0

/-- Each isolated edge and the corner vanish in this SK combination
because the constant term at x=0 is branch independent at either end
when both Wightman weights coincide. Only the x=0 edge survives for unequal weights. -/
def subtractions (p q : End) (a b e r : ℝ) :=
  ((a:ℂ)*p.ct r-(b:ℂ)*p.ct r)*
    (conj (∫ y in r..r⁻¹, q.k I e y) - conj (∫ y in r..r⁻¹, q.k (-I) e y))

def inin (p q : End) (R a b : ℝ) : Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹,
    contour p q R a b e x y - commutator p q R a b e x y) +
    subtractions p q a b e r

lemma endInt (p : End) (j : ℂ) (e r : ℝ) (hr : 0 < r) (hs : r < 1) :
    IntervalIntegrable (p.k j e) volume r r⁻¹ := by
  obtain ⟨h,k⟩ := p.integrable j e r hr hs
  exact (h.const_mul _).add (k.const_mul _)

lemma inin_eq (p q : End) (R a b e r : ℝ) (hr : 0 < r) (hs : r < 1) :
    inin p q R a b e r = channel p q a b e r := by
  let C := ∫ y in r..r⁻¹, conj (q.k I e y) - conj (q.k (-I) e y)
  have ig (j : ℂ) : IntervalIntegrable (fun y => conj (q.k j e y)) volume r r⁻¹ :=
    ⟨conjCLE.toContinuousLinearMap.integrable_comp (endInt q j e r hr hs).1,
      conjCLE.toContinuousLinearMap.integrable_comp (endInt q j e r hr hs).2⟩
  have inner (x : ℝ) : (∫ y in r..r⁻¹, contour p q R a b e x y - commutator p q R a b e x y) =
      (a*p.k I e x-b*p.k (-I) e x)*C := by
    unfold C
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [contour,commutator,time_split,add_sub_cancel_right]
    ring
  have hc (j : ℂ) : (∫ y in r..r⁻¹, conj (q.k j e y)) = conj (∫ y in r..r⁻¹, q.k j e y) :=
    conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (endInt q j e r hr hs)
  have hC : C = conj (∫ y in r..r⁻¹, q.k I e y) - conj (∫ y in r..r⁻¹, q.k (-I) e y) := by
    unfold C
    rw [intervalIntegral.integral_sub (ig _) (ig _),hc,hc]
  unfold inin channel
  simp_rw [inner]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
    ((endInt p _ e r hr hs).const_mul _) ((endInt p _ e r hr hs).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hC]
  simp only [← factorize p q _ _ e r hr hs,End.raw,subtractions,map_add]
  ring

def fromContour (α d l m L : ℝ) (X : ℂ) : Reg := fun e r =>
  let Z := (2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))*X
  let p := line α d l m (-m)
  let q := line α d l m m
  let C := fun P Q a b => inin P Q (Real.exp L) a b e r
  let T := cis ((l-m)*L)*C p p 1 (decay m^2) +
    cis ((l+m)*L)*C q q (decay m^2) 1 +
    (cis (l*L)*Z)*C q p (decay m) (decay m) +
    (cis (l*L)*conj Z)*C p q (decay m) (decay m)
  T + conj T

lemma contour_eval (α d l m L : ℝ) (X : ℂ) (ha : α ≠ 0) :
    Evaluates (fromContour α d l m L X)
      (↑(clockSum l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m))):ℂ) := by
  apply (exchange_eval α d l m L X ha).congr
  intro e r hr hs
  simp only [fromContour,inin_eq _ _ _ _ _ _ _ hr hs,exchange,projected]
end Clock.InIn
