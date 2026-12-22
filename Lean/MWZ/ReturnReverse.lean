module
public import MWZ.ReturnTail
/-! Primitive bound for the later heavy factor evaluated along either contour. The radial segment runs from 0 to the lower endpoint in logarithmic time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}

lemma reverse_bound (p : Model) (a b u : Bool) (hj : 0<mag j) :
    ∃ M : ℝ, 0≤M ∧ ∀ x y : ℝ, 0≤x → y ∈ Icc (0:ℝ) 1 →
     ‖reverseKernel p j a b u (Ray.onRay b x y)‖ ≤
       M * Real.exp (x/2) * Real.exp (mag j/2*Real.exp x*y) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,ha,z⟩ := Ray.uniform hm
  obtain ⟨C,hc,c⟩ := coupling_bound p b u
  refine ⟨C * gain (mag j) * ‖extNorm (mag j)‖ * A, by unfold gain; positivity, ?_⟩
  intro x y hx hy
  have m := (Ray.modes hj hm (z hj) b x hy.1 hy.2 (hy.2.trans_lt (by linarith [Real.two_le_pi]))).1
  have l : ‖Ray.bad a (mag j) p.m (Ray.onRay b x y)‖ ≤
      A * Ray.radiusPower x * Real.exp (mag j*(Real.exp x*y)) := by
    by_cases ab : a=b
    · subst b
      exact (Ray.modes hj hm (z hj) a x hy.1 hy.2 (hy.2.trans_lt (by linarith [Real.two_le_pi]))).2
    have e : Ray.bad a = Ray.good b := by cases a <;> cases b <;> first | rfl | contradiction
    rw [e]
    exact m.trans (le_mul_of_one_le_right (by unfold Ray.radiusPower; positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg hj.le (mul_nonneg (Real.exp_pos _).le hy.1))))
  have H : ‖MWZ.sign b‖ = 1 := by cases b <;> simp [MWZ.sign]
  have n : ‖(LogPlane.mix p b 0 false j u).f (Ray.onRay b x y)‖ =
      ((Real.exp x)^3)⁻¹ * ‖interaction p (Ray.onRay b x y) (.mixing false u)‖ *
      ‖LogPlane.lamp b j u (Ray.onRay b x y)‖ := by
    simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero,mul_one,norm_mul,
      norm_inv,norm_pow,eta_norm,norm_I,H,one_mul]
  rw [reverseKernel,norm_mul,n]
  apply (mul_le_mul (mul_le_mul
     (mul_le_mul_of_nonneg_left (c x y hx hy) (by positivity))
     (light_bound b u hj hx hy) (norm_nonneg _) (by positivity)) l (norm_nonneg _)
     (by unfold gain; positivity)).trans
  have r : Ray.radiusPower x = Real.exp x * Real.exp (x/2) := by
    rw [Ray.radiusPower,←Real.exp_add]; congr 1;ring
  rw [r]
  apply le_of_eq
  have e : Real.exp (mag j*(Real.exp x*y)) =
      Real.exp (mag j/2*Real.exp x*y) * Real.exp (mag j/2*Real.exp x*y) := by
    rw [←Real.exp_add]; congr 1;ring
  rw [e,neg_mul,Real.exp_neg]
  field_simp

lemma segment (F : ℂ → ℂ) (d : Differentiable ℂ F) (z : ℂ) (C : ℝ)
    (H : ∀ t∈Icc (0:ℝ) 1, ‖F (t*z)‖ ≤ C) :
    ‖prim F z‖ ≤ C * ‖z‖ := by
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => prim F (s*z)) (F (t*z)*z) t := by
    apply ((LogPlane.primitive d _).comp t ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const z)).congr_deriv
    simp
  have e := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (H t ⟨ht.1,ht.2.le⟩) (norm_nonneg z))
  simpa only [ofReal_one,one_mul,ofReal_zero,zero_mul,LogPlane.zero d,sub_zero] using e

lemma ray_moment (p : Model) (a b u : Bool) (hj : 0<mag j) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ, 0≤x → y∈Icc (0:ℝ) 1 →
      ‖prim (reverseKernel p j a b u) (Ray.onRay b x y)‖ ≤
        C * Real.exp (3/2*x) * Real.exp (mag j/2*Real.exp x*y) := by
  obtain ⟨M,n,h⟩ := reverse_bound p a b u hj
  refine ⟨M,n,fun x y hx hy => ?_⟩
  have e : ‖Ray.onRay b x y‖ ≤ Real.exp x := by
    apply le_trans _ (Real.add_one_le_exp x)
    have g : ‖(x:ℂ)‖ ≤ x := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    cases b <;> apply (norm_add_le _ _).trans <;> apply add_le_add g <;>
      simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2
  let C := M * Real.exp (x/2) * Real.exp (mag j/2*Real.exp x*y)
  have s (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖reverseKernel p j a b u (t*Ray.onRay b x y)‖ ≤ C := by
    have f : (t:ℂ)*Ray.onRay b x y = Ray.onRay b (t*x) (t*y) := by
      cases b <;> simp [Ray.onRay,Ray.point] <;> ring
    have hx' := mul_le_of_le_one_left hx ht.2
    have hy' := mul_le_of_le_one_left hy.1 ht.2
    rw [f]
    apply (h _ _ (mul_nonneg ht.1 hx) ⟨mul_nonneg ht.1 hy.1,hy'.trans hy.2⟩).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) n)
      (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx') (by positivity))
      hy' (mul_nonneg ht.1 hy.1) (by positivity)
  apply ((segment _ (reverseDiff p j a b u) _ C s).trans
    (mul_le_mul_of_nonneg_left e (by unfold C; positivity))).trans
  rw [show 3/2*x=x/2+x by ring,Real.exp_add]
  unfold C
  exact le_of_eq (by ring)
end MWZ.Return
