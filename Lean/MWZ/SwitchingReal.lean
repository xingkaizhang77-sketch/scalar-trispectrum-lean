module
public import MWZ.SwitchingEdge
/-! Recover both field currents and the exact switch derivative of the real finite-window calculation. At zero inner switch no mismatch remains. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)
include hj hv in
lemma change_real (le : w.a<w.b) (e : ℝ) :
    change p a v j (straight w) e 0 =
      ∫ t in w.a..w.b, exp (e*(t:ℂ)) *
        (Fields.original p hj hv a w t - Fields.rotated p hj w a v t) := by
  unfold change trace
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le le.le]
  intro t ht
  have n := ht.2.trans_lt w.hb
  change (t:ℂ)⁻¹ * difference p a v e j (wave (straight w) p j 0 a) (LogPlane.edge t) = _
  rw [difference,factor_real _ _ n,wave_real p a hj ht,velocity_real p a hj le ht,
    (K_real a hj n).1,(K_real a hj n).2,power_real _ n,edge_eta n]
  have k : (Dyson.leg (mag j) a).k = mag j := rfl
  simp only [Fields.original,Fields.rotated,Fields.both,Fields.old,Fields.oldDot,Fields.X,
    Fields.diff,Pi.add_apply,k]
  ring

include hj in
lemma derivative_real (v : ℝ) (le : w.a<w.b) (e : ℝ) :
    correction p a v j (straight w) e 0 =
      ∫ t in w.a..w.b, ((e:ℂ)*exp (e*(t:ℂ))) * Fields.surface p hj w a v t := by
  unfold correction trace
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le le.le]
  intro t ht
  have n := ht.2.trans_lt w.hb
  change (e:ℂ) * ((t:ℂ)⁻¹ * density p a j e v (wave (straight w) p j 0 a) (LogPlane.edge t)) = _
  rw [density,← scale v e,edge_eta n,factor_real _ _ n,wave_real p a hj ht,
    velocity_real p a hj le ht,(K_real a hj n).1,power_real _ n]
  simp only [Fields.surface,Fields.primitive,Fields.X,Pi.add_apply]
  field_simp [ofReal_ne_zero.mpr n.ne]

include hj hv in
theorem real_check (le : w.a<w.b) (e : ℝ) :
    (∫ t in w.a..w.b, exp (e*(t:ℂ)) *
      (Fields.original p hj hv a w t - Fields.rotated p hj w a v t)) +
    (∫ t in w.a..w.b, ((e:ℂ)*exp (e*(t:ℂ))) * Fields.surface p hj w a v t) =
    exp (e*(w.b:ℂ)) * Fields.surface p hj w a v w.b -
    exp (e*(w.a:ℂ)) * Fields.surface p hj w a v w.a := by
  have u := balance p a hj hv (straight w) le.le e 0
  have r : trace (straight w) a (mismatch p a v e 0 j) = 0 := by simp [trace,mismatch]
  rw [defect,r,zero_add,change_real p a hj hv le,derivative_real p a hj v le,
    surface_real p a hj v e le (right_mem_Icc.mpr le.le),
    surface_real p a hj v e le (left_mem_Icc.mpr le.le)] at u
  linear_combination u
end MWZ.Switching
