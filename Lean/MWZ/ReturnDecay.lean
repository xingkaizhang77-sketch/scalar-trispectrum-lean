module
public import MWZ.ReturnWeight
/-! Light-leg exponential damping on the BD contour dominates the cost of the reverse primitive. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}

lemma strong_plane (b : Bool) (hj : 0<mag j) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖exp (-I*mag j*Dyson.branchSign b*eta (Ray.onRay b x y))‖ ≤
      Real.exp (-(3/4*mag j*Real.exp x)*y) := by
  rw [norm_exp, Real.exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (show 3/4*y ≤ Real.sin y by
    linarith [(Pure.trig hy.1 hy.2).1,hy.1]) (show 0 ≤ mag j*Real.exp x by positivity)
  cases b <;> simp [Ray.onRay,Ray.point,eta,Dyson.branchSign,mul_re,exp_im] <;> linarith

lemma strong_light (b u : Bool) (hj : 0<mag j) (hx : 0≤x) (hy : y∈Icc (0:ℝ) 1) :
    ‖LogPlane.lamp b j u (Ray.onRay b x y)‖ ≤
      gain (mag j) * Real.exp x * (‖extNorm (mag j)‖ * Real.exp (-(3/4*mag j*Real.exp x)*y)) := by
  rw [LogPlane.lamp,norm_mul,norm_mul]
  exact mul_le_mul (polynomial b u hj hx)
    (mul_le_mul_of_nonneg_left (strong_plane b hj hy) (norm_nonneg _))
    (by positivity) (by unfold gain; positivity)

open MWZ.Window.Late
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} 
  (hp : Tendsto (fun i => (W i).a) l atBot)
  (ht : Tendsto (fun i => (W i).b) l future)
  (hθ : θ ∈ Ioc (0:ℝ) 1)

variable (p : Model) (a b u : Bool) (hj : 0<mag j)
include hp ht hθ hj

lemma lamp_rate :
    Rate l W θ (-(3/4*mag j)) (fun i => LogPlane.lamp a j false (pointA a (W i) θ)) := by
  refine ⟨_,(ExpTail.const (gain (mag j)*‖extNorm (mag j)‖)).mul ExpTail.var,?_⟩
  filter_upwards [angles hp ht hθ] with i hi
  have h := strong_light a false hj (Real.log_nonneg hi.1)
    ⟨(half_pos hθ.1).le.trans hi.2.1, hi.2.2⟩
  rw [Real.exp_log (zero_lt_one.trans_le hi.1),← neg_mul, mul_assoc (-(3/4*mag j))] at h
  rw [point_eq]
  exact h.trans_eq (by ring)

omit hj in
lemma phase_rate (A : ℂ) :
    Rate l W θ 0 (fun i => exp (A * pointA a (W i) θ)) := by
  have q : ExpTail (fun t : ℝ => t ^ A.re) :=
    fun e he => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ e he
  refine ⟨_,q.mul (ExpTail.const <| Real.exp |A.im|),?_⟩
  filter_upwards [angles hp ht hθ] with i hi
  have hy : 0 ≤ Y θ (W i) := (half_pos hθ.1).le.trans hi.2.1
  rw [point_eq,norm_exp,Real.rpow_def_of_pos (zero_lt_one.trans_le hi.1),
      zero_mul, Real.exp_zero, mul_one, ←Real.exp_add, Real.exp_le_exp]
  have g : |A.im * Y θ (W i)| ≤ |A.im| := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_of_le_one_right (abs_nonneg _) hi.2.2
  cases a <;> simp [Ray.onRay,Ray.point,mul_re] <;> linarith [abs_le.mp g]

lemma massive_rate :
    Rate l W θ 0 (fun i => Ray.good a (mag j) p.m (pointA a (W i) θ)) ∧
    Rate l W θ 0 (fun i => deriv (Ray.good a (mag j) p.m) (pointA a (W i) θ)) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,_,z⟩ := Ray.uniform hm
  obtain ⟨C,_,c⟩ := Switching.circle hj hm (Pure.allowed hθ.1 hθ.2)
  have q : ExpTail (fun t : ℝ => t ^ (3/2:ℝ)) :=
    fun e he => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ e he
  refine ⟨⟨_,(ExpTail.const A).mul q,?_⟩,⟨_,(ExpTail.const C).mul q,?_⟩⟩
  · filter_upwards [angles hp ht hθ] with i hi
    rw [point_eq,zero_mul,Real.exp_zero,mul_one, Real.rpow_def_of_pos (zero_lt_one.trans_le hi.1),
      mul_comm (Real.log _)]
    exact (Ray.modes hj hm (z hj) a _ ((half_pos hθ.1).le.trans hi.2.1)
      hi.2.2 (hi.2.2.trans_lt (by linarith [Real.two_le_pi]))).1
  · filter_upwards [angles hp ht hθ] with i hi
    rw [point_eq,zero_mul,Real.exp_zero,mul_one, Real.rpow_def_of_pos (zero_lt_one.trans_le hi.1),
      mul_comm (Real.log _)]
    exact c _ _ _ (by linarith [hθ.1,hi.2.1])
      (mul_le_of_le_one_right hθ.1.le (sub_le_self _
        (div_nonneg_of_nonpos (W i).hb.le (W i).ha.le)))
end MWZ.Return
