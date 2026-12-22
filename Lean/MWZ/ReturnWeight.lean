module
public import MWZ.ReturnInitial
/-! Growth of the lower primitive and its two source sums. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}

open MWZ.Window.Late
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} 
  (hp : Tendsto (fun i => (W i).a) l atBot)
  (ht : Tendsto (fun i => (W i).b) l future)
  (hθ : θ ∈ Ioc (0:ℝ) 1)

variable (p : Model) (a b u : Bool) (hj : 0<mag j)
include hp ht hθ hj

lemma moment_rate : Rate l W θ (mag j/2) (fun i => moment p j a b u (W i) θ) := by
  obtain ⟨C,n,H⟩ := ray_moment p a b u hj
  have q : ExpTail (fun t : ℝ => t ^ (3/2:ℝ)) :=
    fun e he => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ e he
  refine ⟨_,(ExpTail.const C).mul q,?_⟩
  filter_upwards [angles hp ht hθ] with i hi
  have r := zero_lt_one.trans_le hi.1
  have g := H _ _ (Real.log_nonneg hi.1) ⟨(half_pos hθ.1).le.trans hi.2.1,hi.2.2⟩
  rw [moment,point_eq,Real.rpow_def_of_pos r,mul_comm (Real.log _)]
  rw [Real.exp_log r,mul_assoc (mag j/2)] at g
  exact g

lemma amount_rate : Rate l W θ (mag j/2) (fun i => amount p j a u (W i) θ) := by
  have z : Rate l W θ (mag j/2) (fun i => pair p j a u (W i).b) := by
    obtain ⟨c,m⟩ := paired_finite p a u hj
    refine ⟨_,ExpTail.const (1+‖c‖),?_⟩
    filter_upwards [angles hp ht hθ,Metric.tendsto_nhds.1 (m.comp ht) 1 one_pos] with i hi he
    rw [Function.comp_apply,dist_eq_norm] at he
    apply (norm_le_norm_sub_add _ c).trans
    apply (add_le_add_left he.le _).trans
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (mul_nonneg (half_pos hj).le (mul_nonneg (zero_le_one.trans hi.1)
        ((half_pos hθ.1).le.trans hi.2.1))))
  exact z.sub ((moment_rate hp ht hθ p a true u hj).add (moment_rate hp ht hθ p a false u hj))

lemma total_rate : Rate l W θ (mag j/2) (fun i => total p j a (W i) θ) :=
  (amount_rate hp ht hθ p a false hj).add (amount_rate hp ht hθ p a true hj)
end MWZ.Return
