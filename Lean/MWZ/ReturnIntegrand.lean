module
public import MWZ.ReturnLight
/-! Exact integrand for the four terminal moments and its angular bound. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


def kernel (p : Model) (j : Vec) (b u : Bool) (z : ℂ) :=
  (LogPlane.mix p b 0 false j u).f z * Ray.good b (mag j) p.m z

lemma smooth (p : Model) (j : Vec) (b u : Bool) : Differentiable ℂ (kernel p j b u) :=
  (LogPlane.mix p b 0 false j u).diff.mul (good_diff _ _ _)

lemma eval_end (p : Model) (j : Vec) (b u : Bool) (g : Path w) (h : w.a≤w.b) :
    endIntegral g b (mag j) p.m (LogPlane.mix p b 0 false j u) =
    prim (kernel p j b u) (g.z b w.b) - prim (kernel p j b u) (g.z b w.a) := by
  rw [←g.eval b h (smooth p j b u)]
  simp only [endIntegral,node,kernel,mul_assoc]

lemma bound (p : Model) (b u : Bool) (hj : 0<mag j) :
    ∃ M : ℝ, 0≤M ∧ ∀ x y : ℝ, 0≤x → y ∈ Icc (0:ℝ) 1 →
     ‖kernel p j b u (Ray.onRay b x y)‖ ≤
       M * Real.exp (x/2) * Real.exp (-(mag j/2*Real.exp x)*y) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,ha,z⟩ := Ray.uniform hm
  obtain ⟨C,hc,c⟩ := coupling_bound p b u
  refine ⟨C * gain (mag j) * ‖extNorm (mag j)‖ * A, by unfold gain; positivity, ?_⟩
  intro x y hx hy
  have m := (Ray.modes hj hm (z hj) b x hy.1 hy.2 (hy.2.trans_lt (by linarith [Real.two_le_pi]))).1
  have H : ‖MWZ.sign b‖ = 1 := by cases b <;> simp [MWZ.sign]
  have n : ‖(LogPlane.mix p b 0 false j u).f (Ray.onRay b x y)‖ =
      ((Real.exp x)^3)⁻¹ * ‖interaction p (Ray.onRay b x y) (.mixing false u)‖ *
      ‖LogPlane.lamp b j u (Ray.onRay b x y)‖ := by
    simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero,mul_one,norm_mul,
      norm_inv,norm_pow,eta_norm,norm_I,H,one_mul]
  rw [kernel,norm_mul,n]
  apply (mul_le_mul (mul_le_mul
     (mul_le_mul_of_nonneg_left (c x y hx hy) (by positivity))
     (light_bound b u hj hx hy) (norm_nonneg _) (by positivity)) m (norm_nonneg _)
     (by unfold gain; positivity)).trans
  have r : Ray.radiusPower x = Real.exp x * Real.exp (x/2) := by
    rw [Ray.radiusPower,←Real.exp_add]; congr 1;ring
  rw [r]
  apply le_of_eq
  field_simp
end MWZ.Return
