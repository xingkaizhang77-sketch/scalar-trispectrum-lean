module
public import Clock.Paper
/-! A shared dip and a channel that survives it. Compare the signed factors
read from (3.32), (3.46), (C.8) with the finite-mass vertex (A.22). -/
open Complex
@[expose] public noncomputable section
namespace Clock.Paper

/-- The numerator of V₋/c, with exactly the same complex denominator as (A.22). -/
def numerator (c l m : ℝ) :=
  Δ (-m) * (Δ (-m) - ix l) - 2 * (1-(c:ℂ)) * ix l ^ 2

lemma numerator_im (c l m : ℝ) :
    (numerator c l m).im = -3/2 * (2*m+l) := by
  norm_num [numerator, Δ, ix, pow_two]
  ring

/-- The leading zero is lifted at finite mass for every nonzero real c. -/
theorem vertex_ne_zero {c l m : ℝ} (hc : c ≠ 0) (hl : 0 < l) (hm : 0 < m) :
    V (1-(c:ℂ)) (ix l) (Δ (-m)) ≠ 0 := by
  have hd : Δ (-m) - ix l ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Δ, ix] at this
  have h : numerator c l m ≠ 0 := by
    intro he
    have hi := numerator_im c l m
    rw [he, zero_im] at hi
    linarith
  rw [V, sub_sub_cancel, one_sub_div (mul_ne_zero (delta_ne (-m)) hd)]
  exact mul_ne_zero (ofReal_ne_zero.mpr hc) (div_ne_zero h (mul_ne_zero (delta_ne (-m)) hd))

/-- At the common large-parameter zero, only the shape term survives in (3.46).
For a nondegenerate hard triangle the signed leading bracket is strictly negative. -/
theorem shared_dip {c l m r t u : ℝ} (hl : m < l) (hm : 0 < m)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (hz : 2*(1-c)*l^2 = m*(l+m)) :
    TeX.collapsed c l m = 0 ∧ TeX.squeezed c l m = 0 ∧
    TeX.singleSoft c l m r t u = -c^2*(l-m)^2/(2*l)*shape l m r t u ∧
    TeX.singleSoft c l m r t u < 0 := by
  have h := hm.trans hl
  have hp : 0 < l+m := by positivity
  have hc : 0 < c := by
    have : 0 < c*l^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 2*l+m by linarith)]
    exact pos_of_mul_pos_left this (sq_nonneg l)
  have hzero : 1-2*(1-c)*l^2/(m*(l+m)) = 0 := by rw [hz, div_self (by positivity), sub_self]
  have hs : TeX.singleSoft c l m r t u = -c^2*(l-m)^2/(2*l)*shape l m r t u := by
    rw [TeX.singleSoft, hzero, mul_zero, add_zero]
    change c^2 * (2*(1-c)*l*(l-m)/(l+m)*(1-(1-c)*l^2/m^2)*shape l m r t u) = _
    rw [show 1-c=m*(l+m)/(2*l^2) by field_simp; nlinarith]
    field_simp
    ring
  have pos (x : ℝ) (hx : 0 < x) (ax : 2*x < 1) : 0 < x*(1-2*x)/den l m x := by
    exact div_pos (mul_pos hx (sub_pos.mpr ax)) (by unfold den; nlinarith)
  have hshape := add_pos (add_pos (pos r hr ar) (pos t ht at')) (pos u hu au)
  refine ⟨by simp [TeX.collapsed,hzero], by simp [TeX.squeezed,hzero], hs, ?_⟩
  rw [hs, neg_mul, neg_div, neg_mul]
  exact neg_lt_zero.mpr (mul_pos (by have := sub_pos.mpr hl; positivity) hshape)

end Clock.Paper
