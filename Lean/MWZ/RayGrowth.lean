module
public import MWZ.RayMatch
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Scale the angular derivative by 1 + k times the radius. The exponential growth rate has leading coefficient k. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane

variable {k m : ℝ} {u du : Wave}
def rateK (m R : ℝ) := R+3+‖Δ m*(3-Δ m)‖
lemma sharp {z : ℂ} {R : ℝ} (h : 1 ≤ R) (hs : ‖(k:ℂ)*eta z‖ ≤ R) (u : State) :
    ‖unitState R (act (LogPlane.V k m z) u)‖ ≤ rateK m R*‖unitState R u‖ := by
  have a : 0<R := by linarith
  have t : ‖(R:ℂ)‖ = R := by simp [abs_of_pos a]
  have i : ‖u.1‖ ≤ ‖unitState R u‖ := norm_fst_le (unitState R u)
  have j : ‖u.2‖ ≤ ‖unitState R u‖*R := by
    have y := norm_snd_le (unitState R u)
    simpa only [unitState,norm_div,t,div_le_iff₀ a] using y
  have v : ‖LogPlane.V k m z‖ ≤ R^2 + ‖Δ m*(3-Δ m)‖*R := by
    unfold LogPlane.V
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hs 2)
      (le_mul_of_one_le_right (norm_nonneg _) h)
  rw [Prod.norm_def,max_le_iff]
  change ‖u.2‖ ≤ _ ∧ ‖(3*u.2-LogPlane.V k m z*u.1)/(R:ℂ)‖ ≤ _
  constructor
  · rw [mul_comm]
    exact j.trans (mul_le_mul_of_nonneg_left (by unfold rateK;linarith [norm_nonneg (Δ m*(3-Δ m))]) (norm_nonneg _))
  rw [norm_div,t,div_le_iff₀ a]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
  apply (add_le_add (mul_le_mul_of_nonneg_left j (by norm_num : 0≤(3:ℝ)))
    (mul_le_mul v i (norm_nonneg _) (by positivity))).trans
  unfold rateK
  exact le_of_eq (by ring)

theorem growth (h : Free k (Δ m) u du) (hk : 0<k) (x θ : ℝ) :
    ‖continueMode k m u du (x+θ*I) |>.1‖ ≤
      ‖unitState (1+k*Real.exp x) (LogPlane.dataAt u du x)‖ *
        Real.exp (|θ| * (rateK m (1+k*Real.exp x))) := by
  let R := 1+k*Real.exp x
  have hx : 1≤R := le_add_of_nonneg_right (by positivity)
  let a := (θ:ℂ)*I
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*a
  let F := fun t => continueMode k m u du (z t)
  let D := fun t => act (LogPlane.V k m (z t)) (F t)
  let A := fun t => unitState R (F t)
  let B := fun t => a • unitState R (D t)
  have der (t : ℝ) : HasDerivAt A (B t) t := by
    have r : HasDerivAt z a t := by simpa [z] using ((dreal t).mul_const a).const_add (x:ℂ)
    have v : HasDerivAt F (a • D t) t := (eqn h (z t)).scomp t r
    have v1 : HasDerivAt (fun x => (F x).1) (a*(D t).1) t := v.fst
    have v2 : HasDerivAt (fun x => (F x).2) (a*(D t).2) t := v.snd
    apply (HasDerivAt.prodMk v1 (v2.div_const (R:ℂ))).congr_deriv
    simp [B,unitState,mul_div_assoc]
  have c := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  have b (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : ‖B t‖ ≤ |θ| * (rateK m R) * ‖A t‖ + 0 := by
    have l : ‖(k:ℂ)*eta (z t)‖ ≤ R := by
      rw [show z t = (x:ℂ)+↑(t*θ)*I by simp [z,a,mul_assoc],norm_mul,LogPlane.radius,norm_real,Real.norm_eq_abs,abs_of_pos hk]
      exact le_add_of_nonneg_left zero_le_one
    unfold B
    rw [norm_smul,show ‖a‖ = |θ| by simp [a],add_zero,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sharp hx l (F t)) (abs_nonneg _)
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le c.continuousOn
    (fun t _ => (der t).hasDerivWithinAt) (le_refl ‖A 0‖) b 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0,sub_zero,mul_one] at bound
  have j := (norm_fst_le (A 1)).trans bound
  simp only [A,F,z,a,ofReal_one,one_mul,ofReal_zero,zero_mul,add_zero,continue_real h] at j
  exact j

lemma control (u du : Wave) (hk : 0<k) (x : ℝ) :
    ‖unitState (1+k*Real.exp x) (LogPlane.dataAt u du x)‖ ≤
      max ‖u (time x)‖ (‖du (time x)‖/k) := by
  simp only [Prod.norm_def,unitState,LogPlane.dataAt,norm_div,norm_mul,
    show ‖(time x:ℂ)‖ = Real.exp x by simp [time],
    show ‖((1+k*Real.exp x:ℝ):ℂ)‖ = 1+k*Real.exp x by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]]
  apply max_le_max le_rfl
  rw [div_le_div_iff₀ (by positivity) hk]
  nlinarith [norm_nonneg (du (time x))]

end MWZ.Ray
