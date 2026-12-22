module
public import MWZ.ReturnIntegrand
/-! An arc joining the real lower endpoint to the BD endpoint costs O(1/√T) for either branch, uniformly in inclination. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


lemma path_der (b : Bool) (x y : ℝ) :
    HasDerivAt (Ray.onRay b x) (dir b 1) y := by
  have h := Complex.ofRealCLM.hasDerivAt (x:=y)
  change HasDerivAt (fun t => Ray.onRay b x t) _ _
  cases b
  · simpa [Ray.onRay,Ray.point,dir,Pi.add_def] using ((hasDerivAt_const y (x:ℂ)).add (h.mul_const I))
  · simpa [Ray.onRay,Ray.point,dir,Pi.add_def] using ((hasDerivAt_const y (x:ℂ)).add (h.neg.mul_const I))

lemma cap (b : Bool) (x r : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    prim F (Ray.onRay b x r) - prim F x =
      ∫ t : ℝ in 0..r, dir b 1 * F (Ray.onRay b x t) := by
  have c : Continuous (Ray.onRay b x) := continuous_iff_continuousAt.mpr fun t =>
    (path_der b x t).continuousAt
  have n : Ray.onRay b x 0 = x := by cases b <;> simp [Ray.onRay,Ray.point]
  conv_lhs => rhs; rw [← n]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
    ((primitive hF _).comp t (path_der b x t)).congr_deriv (mul_comm _ _))
  exact (continuous_const.mul (hF.continuous.comp c)).intervalIntegrable _ _

lemma decay_integral (k r : ℝ) (hk : 0<k) :
    (∫ t : ℝ in 0..r, Real.exp (-k*t)) ≤ 1/k := by
  have n (t : ℝ) :
      HasDerivAt (fun s => -Real.exp (-k*s)/k) (Real.exp (-k*t)) t := by
    apply (((((hasDerivAt_id' t).const_mul (-k)).exp).neg).div_const k).congr_deriv
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => n t)
    (by exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-k*t))).intervalIntegrable _ _)]
  simp only [mul_zero,Real.exp_zero,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left (by exact neg_nonpos.mpr (by positivity))

lemma arc_bound (p : Model) (b u : Bool) (hj : 0<mag j) :
    ∃ C : ℝ, 0≤C ∧ ∀ x r : ℝ, 0 ≤ x → r ∈ Icc (0:ℝ) 1 →
      ‖prim (kernel p j b u) (Ray.onRay b x r) - prim (kernel p j b u) x‖ ≤
        C * Real.exp (-(x/2)) := by
  obtain ⟨M,hM,H⟩ := bound p b u hj
  refine ⟨M * (2/mag j),by positivity,?_⟩
  intro x r hx hr
  let k := mag j/2*Real.exp x
  have hk : 0 < k := by unfold k; positivity
  have i : Continuous (fun t => dir b 1 * kernel p j b u (Ray.onRay b x t)) :=
    continuous_const.mul ((smooth p j b u).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (path_der b x t).continuousAt))
  have a : ‖dir b 1‖ = 1 := by cases b <;> simp [dir]
  rw [cap b x r (smooth p j b u)]
  apply (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
  have d : Continuous (fun t : ℝ => M * Real.exp (x/2) * Real.exp (-k*t)) := by fun_prop
  apply (intervalIntegral.integral_mono_on hr.1 (i.norm.intervalIntegrable _ _)
    (d.intervalIntegrable _ _) (fun t ht => by
      rw [norm_mul,a,one_mul]
      exact H x t hx ⟨ht.1,ht.2.trans hr.2⟩)).trans
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (decay_integral k r hk) (by positivity)).trans
  apply le_of_eq
  unfold k
  rw [Real.exp_neg,show Real.exp x = Real.exp (x/2) * Real.exp (x/2) by
    rw [←Real.exp_add,add_halves]]
  field_simp
end MWZ.Return
