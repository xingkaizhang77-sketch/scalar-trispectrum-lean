module
public import MWZ.RayCurve
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! On an ordered line only the later endpoint may grow. Split its exponential evenly over the two vertices. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {w : Cutoffs} {θ φ k m A t u : ℝ}
def height (A t : ℝ) := A * Ray.radiusPower (Real.log (-t))
def budget (b θ A k t : ℝ) := height A t * Real.exp (k/2*θ*(b-t))
lemma nn (hA : 0≤A) (t : ℝ) : 0 ≤ height A t := mul_nonneg hA (Real.exp_pos _).le
lemma ok (hA : 0≤A) (b θ k t : ℝ) : 0 ≤ budget b θ A k t := mul_nonneg (nn hA _) (Real.exp_pos _).le

variable (h : Allowed θ φ) (hm : m≠0) (hA : 0≤A) (hk : 0<k) (P : Ray.profile k m A)
include h hm hA hk P

lemma oneEnd (a : Bool) (ht : t∈Icc w.a w.b) :
    ‖Ray.good a k m ((curve w θ φ).z a t)‖ ≤ height A t ∧
    ‖Ray.bad a k m ((curve w θ φ).z a t)‖ ≤ height A t * Real.exp (k*θ*(w.b-t)) := by
  rw [coordinates]
  obtain ⟨l,r,_,x⟩ := range w h ht
  obtain ⟨p,q⟩ := Ray.modes hk hm P a (Real.log (-t)) l (r.trans h.small) (r.trans_lt h.sector)
  rw [Real.exp_log (neg_pos.mpr (ht.2.trans_lt w.hb))] at q
  refine ⟨p,q.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nn hA t))⟩
  rw [mul_assoc k θ]
  exact mul_le_mul_of_nonneg_left x hk.le

lemma line_bound (a b : Bool) (ht : t∈Icc w.a w.b) (hu : u∈Icc w.a w.b) :
    ‖LogPlane.bond (curve w θ φ) a b k m t u‖ ≤ budget w.b θ A k t * budget w.b θ A k u := by
  let g := curve w θ φ
  have s := h.pos
  have gd (a : Bool) {t : ℝ} (ht : t∈Icc w.a w.b) :
      ‖Ray.good a k m (g.z a t)‖ ≤ budget w.b θ A k t := by
    apply (oneEnd h hm hA hk P a ht).1.trans
    exact le_mul_of_one_le_right (nn hA _) (Real.one_le_exp_iff.mpr
      (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)))
  have ord (a : Bool) {t u : ℝ} (ht : t∈Icc w.a w.b) (hu : u∈Icc w.a w.b) (l : u ≤ t) :
      ‖Ray.bad a k m (g.z a t) * Ray.good a k m (g.z a u)‖ ≤
        budget w.b θ A k t * budget w.b θ A k u := by
    rw [norm_mul]
    apply (mul_le_mul (oneEnd h hm hA hk P a ht).2 (oneEnd h hm hA hk P a hu).1 (norm_nonneg _)
      (mul_nonneg (nn hA t) (Real.exp_pos _).le)).trans
    rw [budget,budget,mul_mul_mul_comm,← Real.exp_add,mul_right_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn hA t) (nn hA u))
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left l (show 0≤k*θ by positivity)]
  cases a <;> cases b
  · by_cases l : u<t
    · simpa [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,l,Ray.bad,Ray.good,g] using ord false ht hu l.le
    · simpa [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,l,Ray.bad,Ray.good,g,mul_comm] using ord false hu ht (le_of_not_gt l)
  · rw [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,norm_mul]
    exact mul_le_mul (gd false ht) (gd true hu) (norm_nonneg _) (ok hA _ _ _ _)
  · rw [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,norm_mul]
    exact mul_le_mul (gd true ht) (gd false hu) (norm_nonneg _) (ok hA _ _ _ _)
  · by_cases l : u<t
    · simpa [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,l,Ray.bad,Ray.good,g] using ord true ht hu l.le
    · simpa [LogPlane.bond,LogPlane.kernel,QFT.InIn.propagator,l,Ray.bad,Ray.good,g,mul_comm] using ord true hu ht (le_of_not_gt l)
end MWZ.Pure
