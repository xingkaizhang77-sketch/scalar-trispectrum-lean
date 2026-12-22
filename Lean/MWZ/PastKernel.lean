module
public import MWZ.PastMean
/-! Differentiate the integral with respect to inverse damping time.
The time variable can be a whole tuple, and the weight uses its sup norm. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window
variable {n : ℕ}

def simple (e x : ℝ) : ℂ := exp (-(e:ℂ)*x)

lemma kernel (x : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun y : ℝ => (y:ℂ) * simple y⁻¹ x) (damping t⁻¹ x) t := by
  unfold simple damping
  simp only [ofReal_inv]
  have i := ofReal_ne_zero.mpr ht.ne'
  apply ((dreal t).mul (((dreal t).inv i).neg.mul_const (x:ℂ)).cexp).congr_deriv
  simp only [Pi.neg_apply, Pi.inv_apply]
  field_simp

lemma simple_norm (e x : ℝ) : ‖simple e x‖ = Real.exp (-(e*x)) := by
  simp [simple,norm_exp]

lemma upper {e t x : ℝ} (he : 0<e) (ht : 2*e ≤ t) (hx : 0≤x) :
    ‖damping t x‖ ≤ 2 * ‖simple e x‖ := by
  have u : 0 ≤ t := by linarith
  rw [simple_norm,damping,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
  rw [norm_one,norm_mul,norm_real,norm_real,Real.norm_of_nonneg u,Real.norm_of_nonneg hx]
  rw [show exp (-(t:ℂ)*x) = simple t x by rfl,simple_norm]
  have a : 1 + t*x ≤ 2 * Real.exp (t*x/2) := by linarith [Real.add_one_le_exp (t*x/2)]
  apply (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

variable {ν : Measure (Times n)} {S : Times n → ℂ}

def laplace (f : ℝ → ℝ → ℂ) (ν : Measure (Times n)) (S : Times n → ℂ) (e : ℝ) :=
  ∫ t, f e ‖t‖ * S t ∂ν

theorem differentiable (m : AEStronglyMeasurable S ν)
    (u : ∀ e : ℝ, 0<e → Integrable (fun t => simple e ‖t‖ * S t) ν)
    (t : ℝ) (ht : 0<t) :
    Integrable (fun y => damping t⁻¹ ‖y‖ * S y) ν ∧
    HasDerivAt (fun t : ℝ => (t:ℂ) * laplace simple ν S t⁻¹) (laplace damping ν S t⁻¹) t := by
  let F (t : ℝ) (y : Times n) := (t:ℂ) * (simple t⁻¹ ‖y‖ * S y)
  let F' (t : ℝ) (y : Times n) := damping t⁻¹ ‖y‖ * S y
  have g : AEStronglyMeasurable (F' t) ν := by
    have a : Continuous (fun y : Times n => damping t⁻¹ ‖y‖) := by unfold damping; fun_prop
    exact a.aestronglyMeasurable.mul m
  have a : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have p : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) ν := by
    filter_upwards [a] with x h
    exact ((u x⁻¹ (inv_pos.mpr (by linarith [h.1]))).const_mul (x:ℂ)).aestronglyMeasurable
  have b := (u (4*t)⁻¹ (by positivity)).norm.const_mul 2
  have w : ∀ᵐ y ∂ν, ∀ x ∈ Ioo (t/2) (2*t), ‖F' x y‖ ≤ 2 * ‖simple (4*t)⁻¹ ‖y‖ * S y‖ := by
    refine .of_forall fun y x hx => ?_
    have s : 2 * (4*t)⁻¹ ≤ x⁻¹ := by
      have h : 0<x := by linarith [hx.1]
      field_simp
      linarith [hx.2]
    unfold F'; rw [norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (upper (by positivity) s (norm_nonneg _)) (norm_nonneg _)
  have d : ∀ᵐ y ∂ν, ∀ x ∈ Ioo (t/2) (2*t), HasDerivAt (fun x => F x y) (F' x y) x := by
    refine .of_forall fun y x hx => ?_
    simpa only [F,F',mul_assoc] using
      (kernel ‖y‖ (show 0<x by linarith [hx.1])).mul_const (S y)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le a p
    ((u _ (inv_pos.mpr ht)).const_mul (t:ℂ)) g w b d
  exact ⟨h.1,by simpa only [F,F',integral_const_mul,laplace] using h.2⟩
end MWZ.Past
