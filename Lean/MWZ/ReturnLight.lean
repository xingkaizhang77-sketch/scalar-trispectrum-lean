module
public import MWZ.SwitchingBD
/-! At the past cap the positive and negative frequency factors follow opposite inclinations. Keep the exponential from the light leg and the exact power of the Jacobian. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


lemma eta_norm (b : Bool) (x y : ℝ) :
    ‖eta (Ray.onRay b x y)‖ = Real.exp x := by
  cases b <;> simp [eta,Ray.onRay,Ray.point,norm_exp]

lemma phasor (p : Model) (b : Bool) (A : ℂ) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖phaseAt p false A (Ray.onRay b x y)‖ ≤
      ‖Window.charge false A‖ * Real.exp |p.l| := by
  rw [phaseAt,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have t : |p.l*y| ≤ |p.l| := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  cases b <;> simp [Ray.onRay,Ray.point,mul_re,mul_im] <;> linarith [abs_le.mp t]

lemma coupling_bound (p : Model) (b u : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ, 0 ≤ x → y∈Icc (0:ℝ) 1 →
      ‖interaction p (Ray.onRay b x y) (.mixing false u)‖ ≤ C * Real.exp x := by
  cases u
  · refine ⟨‖Window.charge false (-I*p.α/(p.Λ:ℂ))‖ * Real.exp |p.l|,by positivity,?_⟩
    intro x y hx hy
    exact (phasor p b _ hy).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hx))
  · refine ⟨‖Window.charge false (-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ))‖ * Real.exp |p.l|,
      by positivity,?_⟩
    intro x y _ hy
    rw [interaction,norm_mul,norm_neg,eta_norm]
    exact mul_le_mul_of_nonneg_right (phasor p b _ hy) (Real.exp_pos _).le

lemma plane_bound (b : Bool) (hj : 0<mag j) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖exp (-I*mag j*Dyson.branchSign b*eta (Ray.onRay b x y))‖ ≤
      Real.exp (-(mag j/2*Real.exp x)*y) := by
  rw [norm_exp, Real.exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (show y/2 ≤ Real.sin y by
    linarith [(Pure.trig hy.1 hy.2).1,hy.1]) (show 0 ≤ mag j*Real.exp x by positivity)
  cases b <;> simp [Ray.onRay,Ray.point,eta,Dyson.branchSign,mul_re,exp_im] <;> linarith

def gain (k : ℝ) := 1+k+k^2

lemma polynomial (b u : Bool) (hj : 0<mag j) (hx : 0≤x) :
    ‖(if u then (mag j:ℂ)^2 * eta (Ray.onRay b x y)
      else 1+I*mag j*(Dyson.branchSign b*eta (Ray.onRay b x y)))‖ ≤
        gain (mag j) * Real.exp x := by
  have s : ‖Dyson.branchSign b‖ = 1 := by cases b <;> simp [Dyson.branchSign]
  have n : ‖(mag j:ℂ)‖ = mag j := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hj]
  cases u
  · apply (norm_add_le _ _).trans
    simp only [norm_one,norm_mul,norm_I,s,n,one_mul,eta_norm,gain]
    nlinarith [Real.one_le_exp_iff.mpr hx,show 0 ≤ mag j ^ 2 * Real.exp x by positivity]
  · simp only [ite_true,norm_mul,norm_pow,n,eta_norm]
    exact mul_le_mul_of_nonneg_right (by unfold gain; linarith) (Real.exp_pos _).le

lemma light_bound (b u : Bool) (hj : 0<mag j) (hx : 0≤x) (hy : y∈Icc (0:ℝ) 1) :
    ‖LogPlane.lamp b j u (Ray.onRay b x y)‖ ≤
      gain (mag j) * Real.exp x * (‖extNorm (mag j)‖ * Real.exp (-(mag j/2*Real.exp x)*y)) := by
  rw [LogPlane.lamp,norm_mul,norm_mul]
  exact mul_le_mul (polynomial b u hj hx)
    (mul_le_mul_of_nonneg_left (plane_bound b hj hy) (norm_nonneg _))
    (by positivity) (by unfold gain; positivity)
end MWZ.Return
