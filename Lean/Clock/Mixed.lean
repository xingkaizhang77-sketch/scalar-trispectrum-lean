module
public import Clock.Convolution

/-! Diagram (e). Product rule and Green identity before removing
either time cutoff. k² = p²+q²+2 dot at the retained soft order. -/
open Set MeasureTheory
@[expose] public noncomputable section
namespace Clock.InIn
def contraction (dot : ℂ) (U V dU dV : Wave) (x : ℝ) :=
  -(x:ℂ)^2 * (dU x*dV x+dot*U x*V x)
def dprod (U V dU dV : Wave) (x : ℝ) := dU x*V x+U x*dV x

lemma product_eq {p q k dot : ℂ} {U V dU dV : Wave}
    (hu : Free p 0 U dU) (hv : Free q 0 V dV) (hk : k^2 = p^2+q^2+2*dot)
    (x : ℝ) (hx : x < 0) :
    HasDerivAt (U*V) (dprod U V dU dV x) x ∧ HasDerivAt (dprod U V dU dV)
      ((2*x*dprod U V dU dV x-(k*x)^2*(U*V) x-2*contraction dot U V dU dV x)/(x:ℂ)^2) x := by
  refine ⟨(hu.d x hx).mul (hv.d x hx),?_⟩
  apply (((hu.dd x hx).mul (hv.d x hx)).add ((hu.d x hx).mul (hv.dd x hx))).congr_deriv
  have hn := Complex.ofReal_ne_zero.mpr hx.ne
  simp only [potential,contraction,dprod,Pi.mul_apply,mul_pow,hk]
  field_simp
  ring

lemma mixed_reduction {p q k dot z : ℂ} {U V dU dV S G D F : Wave}
    {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (hu : Free p 0 U dU) (hv : Free q 0 V dV) (hk : k^2 = p^2+q^2+2*dot)
    (hs : ∀ x ∈ uIcc a b, HasDerivAt S (z*S x/x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt G (D x) x)
    (hd : ∀ x ∈ uIcc a b, HasDerivAt D
      ((F x+2*x*D x-potential k z x*G x)/(x:ℂ)^2) x)
    (hf : ContinuousOn F (uIcc a b)) :
    let P := U*V
    let Q := dprod U V dU dV
    let J := contraction dot U V dU dV
    let W := flux z S P Q G D
    (∫ x in a..b, rhs S J G x) =
      -(∫ x in a..b, rhs S P F x)/2 - z*(∫ x in a..b, lhs S Q G x) - (W b-W a)/2 := by
  intro P Q J W
  have h := negInterval ha hb
  have hp := product_eq hu hv hk
  have hn (x : ℝ) (hx : x ∈ uIcc a b) := Complex.ofReal_ne_zero.mpr (mem_Iio.mp (h hx)).ne
  have dw : ∀ x ∈ uIcc a b, HasDerivAt W
      (-2*z*lhs S Q G x - rhs S P F x - 2*rhs S J G x) x := by
    intro x hx
    obtain ⟨dp,dq⟩ := hp x (h hx)
    have ds := hs x hx
    have v := ((((ds.const_mul z).div (dreal x) (hn x hx)).mul dp).add (ds.mul dq))
    have w := ((hg x hx).mul v).sub (((hd x hx).mul ds).mul dp)
    apply (w.div ((dreal x).pow 2) (pow_ne_zero 2 (hn x hx))).congr_deriv
    simp only [lhs,rhs,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply,
      J,P,Q,potential]
    field_simp [hn x hx]
    ring
  have cs : ContinuousOn S (uIcc a b) := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn G (uIcc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have cp : ContinuousOn P (uIcc a b) := fun x hx => (hp x (h hx)).1.continuousAt.continuousWithinAt
  have cq : ContinuousOn Q (uIcc a b) := fun x hx => (hp x (h hx)).2.continuousAt.continuousWithinAt
  have cj : ContinuousOn J (uIcc a b) := by
    have cu : ContinuousOn U (uIcc a b) := fun x hx => (hu.d x (h hx)).continuousAt.continuousWithinAt
    have cv : ContinuousOn V (uIcc a b) := fun x hx => (hv.d x (h hx)).continuousAt.continuousWithinAt
    have du : ContinuousOn dU (uIcc a b) := fun x hx => (hu.dd x (h hx)).continuousAt.continuousWithinAt
    have dv : ContinuousOn dV (uIcc a b) := fun x hx => (hv.dd x (h hx)).continuousAt.continuousWithinAt
    unfold J contraction
    exact ((Complex.continuous_ofReal.pow 2).neg.continuousOn).mul ((du.mul dv).add ((continuousOn_const.mul cu).mul cv))
  have ca : ContinuousOn (fun x : ℝ => -1/(x:ℂ)) (uIcc a b) :=
    continuousOn_const.div Complex.continuous_ofReal.continuousOn hn
  have il : IntervalIntegrable (lhs S Q G) volume a b :=
    ((((ca.pow 3).mul cs).mul cq).mul cg).intervalIntegrable
  have ir : IntervalIntegrable (rhs S P F) volume a b :=
    ((((ca.pow 4).mul hf).mul cs).mul cp).intervalIntegrable
  have ij : IntervalIntegrable (rhs S J G) volume a b :=
    ((((ca.pow 4).mul cg).mul cs).mul cj).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dw
    (((il.const_mul (-2*z)).sub ir).sub (ij.const_mul 2))
  rw [intervalIntegral.integral_sub ((il.const_mul _).sub ir) (ij.const_mul _),
    intervalIntegral.integral_sub (il.const_mul _) ir,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  rw [← e]
  ring
end Clock.InIn
