module
public import MWZ.LogPlaneMode
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Finite complex contours for both SK branches. Keep the original integration measure and put the change of variables in the integrand. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window

structure Path (w : Cutoffs) where
  z : Bool → ℝ → ℂ
  d : Bool → ℝ → ℂ
  der : ∀ b t, t ∈ Icc w.a w.b → HasDerivAt (z b) (d b t) t
  cont : ∀ b, ContinuousOn (d b) (Icc w.a w.b)

variable {w : Cutoffs}
def edge (t : ℝ) : ℂ := Real.log (-t)
lemma edge_der {t : ℝ} (h : t < 0) : HasDerivAt edge (t:ℂ)⁻¹ t := by
  apply (((hasDerivAt_id' t).neg.log (neg_ne_zero.mpr h.ne)).ofReal_comp).congr_deriv
  simp
lemma edge_time {t : ℝ} (h : t < 0) : time (Real.log (-t)) = t := by
  rw [time,Real.exp_log (neg_pos.mpr h),neg_neg]
lemma edge_eta {t : ℝ} (h : t < 0) : eta (edge t) = t := by
  rw [edge,eta_time,edge_time h]

def straight (w : Cutoffs) : Path w where
  z _ := edge
  d _ t := (t:ℂ)⁻¹
  der _ _ ht := edge_der (ht.2.trans_lt w.hb)
  cont _ := continuous_ofReal.continuousOn.inv₀ fun _ ht =>
    ofReal_ne_zero.mpr (ht.2.trans_lt w.hb).ne

namespace Path
variable (g : Path w) (b : Bool)
def jac (t : ℝ) := (t:ℂ)^4 * g.d b t
lemma continuous : ContinuousOn (g.z b) (Icc w.a w.b) :=
  fun t ht => (g.der b t ht).continuousAt.continuousWithinAt
lemma jac_cont : ContinuousOn (g.jac b) (Icc w.a w.b) :=
  (continuous_ofReal.pow 4).continuousOn.mul (g.cont b)

lemma change_var (h : w.a ≤ w.b) (f : ℝ → ℂ) :
    (∫ t, g.jac b t * f t ∂window w) =
      ∫ t in w.a..w.b, g.d b t * f t := by
  rw [window, Dyson.Chart.integral _ h]
  apply intervalIntegral.integral_congr
  change EqOn _ _ (uIcc w.a w.b)
  rw [uIcc_of_le h]
  intro t ht
  have n := ofReal_ne_zero.mpr (ht.2.trans_lt w.hb).ne
  change (-1/(t:ℂ))^4 * (g.jac b t * f t) = _
  unfold jac
  field_simp


variable {u v : ℝ} {f : ℂ → ℂ}
lemma regular (hf : Differentiable ℂ f) (h : uIcc u v ⊆ Icc w.a w.b) :
    IntervalIntegrable (fun t => g.d b t * f (g.z b t)) volume u v :=
  ((g.cont b |>.mul (hf.continuous.comp_continuousOn (g.continuous b))).mono h).intervalIntegrable

lemma ftc (hf : Differentiable ℂ f) (h : uIcc u v ⊆ Icc w.a w.b) :
    (∫ t in u..v, g.d b t * f (g.z b t)) =
      prim f (g.z b v) - prim f (g.z b u) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (g.regular b hf h)
  intro t ht
  exact ((primitive hf (g.z b t)).comp t (g.der b t (h ht))).congr_deriv (mul_comm _ _)

lemma eval (h : w.a ≤ w.b) (hf : Differentiable ℂ f) :
    (∫ t, g.jac b t * f (g.z b t) ∂window w) =
      prim f (g.z b w.b) - prim f (g.z b w.a) := by
  rw [g.change_var b h (fun t => f (g.z b t))]
  exact g.ftc b hf (by rw [uIcc_of_le h])
end Path
end MWZ.LogPlane
