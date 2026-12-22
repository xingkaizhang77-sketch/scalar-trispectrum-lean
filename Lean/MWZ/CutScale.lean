module
public import MWZ.CutRay
public import MWZ.HardPairLimit
/-! Restore physical units on either branch. Keep the exact soft correction
to the spatial scalar product separate from the leading integrand. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.Window MWZ.Window.Split

lemma scalar_product {i j : Vec} (h : mag i = mag j) :
    scalar i j = -(mag j)^2 + mag (i+j)^2/2 := by
  have k : scalar (i+j) (i+j) = scalar i i + scalar j j + 2*scalar i j := by
    simp only [scalar, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [← mag_square,← mag_square,← mag_square,h] at k
  linarith

def current (E : End) (r dot : ℝ) (a : Bool) (t : ℝ) :=
  let U := Dyson.leg r a
  E.u*(U.f t)^2 + E.v*Bulk.cross U U dot t

theorem spatial {i j : Vec} (h : mag i = mag j) (E : End) (a : Bool) (t : ℝ) :
    current E (mag j) (scalar i j) a t =
    current E (mag j) (-(mag j)^2) a t -
    mag (i+j)^2/2 * E.v * (t:ℂ)^2 * ((Dyson.leg (mag j) a).f t)^2 := by
  rw [scalar_product h]
  simp only [current,Bulk.cross,contraction,ofReal_add,ofReal_neg,ofReal_div,ofReal_pow,ofReal_ofNat]
  ring

def pol (E : End) (j X : ℂ) :=
    E.u*(1+j*X/2)^2 + E.v * (X^2/4*((1+j*X/2)^2-(X/2)^2))

set_option maxHeartbeats 800000 in
theorem current_eq (E : End) (r : ℝ) (a : Bool) (t : ℝ) :
    current E r (-r^2) a t =
    extNorm r ^ 2 * exp (-(I*MWZ.sign a * ((2*(r:ℂ))*(-t)))) *
    pol E (I*MWZ.sign a) (2*(r:ℂ)*(-t)) := by
  have e : exp (-(I*MWZ.sign a * ((2*(r:ℂ))*(-t)))) =
      exp (-I*r*Dyson.branchSign a*t)^2 := by
    rw [sq,← Complex.exp_add]
    congr 1
    cases a <;> simp [MWZ.sign,Dyson.branchSign] <;> ring
  rw [e]
  have h : Dyson.branchSign a = - MWZ.sign a := by cases a <;> simp [Dyson.branchSign,MWZ.sign]
  simp only [current,pol,Dyson.leg,Bulk.external,Bulk.cross,contraction,light,plane,h,ofReal_neg,ofReal_pow]
  ring

lemma power_eq (l v : ℝ) {t : ℝ} (ht : t < 0) :
    (-1/(t:ℂ))^4 * Bulk.power (ix l) t * Bulk.power (Δ v) t =
      (↑(-t:ℝ):ℂ)^(s (l+v)-1) := by
  have h := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  rw [show s (l+v)-1 = -((4:ℕ):ℂ) + ix l + Δ v by unfold s Δ ix; push_cast; ring,
      cpow_add _ _ h,cpow_add _ _ h,cpow_neg,cpow_natCast]
  simp only [Bulk.power,ofReal_neg]
  ring

lemma rescale (r : ℝ) (hr : 0 < r) (z : ℂ) {t : ℝ} (ht : t < 0) :
    (↑(-t:ℝ):ℂ)^(z-1) =
    2*(r:ℂ) * (2*(r:ℂ))^(-z) * (2*(r:ℂ)*(-t))^(z-1) := by
  have h : 2*(r:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hr.ne')
  rw [← ofReal_neg,sep h (neg_pos.mpr ht),← mul_assoc,mul_assoc (2*(r:ℂ)) (_ ^ (-z)),
      ← cpow_add _ _ h,show -z+(z-1)= -1 by ring,cpow_neg,cpow_one,mul_inv_cancel₀ h,one_mul]

theorem physical_density (E : End) (l v : ℝ) (he : E.w = l+v)
    {r t : ℝ} (hr : 0 < r) (ht : t < 0) (a : Bool) :
    (-1/(t:ℂ))^4 * Bulk.power (ix l) t * Bulk.power (Δ v) t * current E r (-r^2) a t =
    2*(r:ℂ) * extNorm r ^ 2 * (2*(r:ℂ))^(-s E.w) *
      density E (I*MWZ.sign a) (2*(r:ℂ)*(-t)) := by
  rw [power_eq l v ht,← he,rescale r hr _ ht,current_eq]
  unfold density pol
  ring
end MWZ.Ray
