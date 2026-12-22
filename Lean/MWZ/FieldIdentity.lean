module
public import MWZ.FieldSeven
/-! Original current versus the ordered rotated arm. The original hard
line is the field transform of the solution on the same window. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

variable {i j : Vec} (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2) (b : Bool)

def original (w : Cutoffs) (x : ℝ) :=
  let U := Dyson.leg (mag j) b
  let G := both p hj w b hv
  Bulk.power (Δ v) x/(x:ℂ)^4 *
    orig p (Δ v) ((U.k*x)^2) (X p x) (U.f x) (x*U.v x)
      (old p U G.f x) (oldDot p U G.v x)

def exchange (w : Cutoffs) := scaleF p b * ∫ x in w.a..w.b, original p hj hv b w x

lemma pair_poly (z : ℂ) (a b r d e f : ℝ → ℂ)
        (ha : ContinuousOn a (Iio (0:ℝ))) (hb : ContinuousOn b (Iio (0:ℝ)))
        (hr : ContinuousOn r (Iio (0:ℝ))) (hd : ContinuousOn d (Iio (0:ℝ)))
        (he : ContinuousOn e (Iio (0:ℝ))) (hf : ContinuousOn f (Iio (0:ℝ))) :
        
        ContinuousOn (fun x => orig p z (a x) (b x) (r x) (d x)
          (shift p (b x) (r x) (e x)) (slope p (b x) (r x) (d x) (f x))) (Iio (0:ℝ)) ∧
        ContinuousOn (fun x => rot p (a x) (b x) (r x) (d x) (e x)) (Iio (0:ℝ)) := by
  unfold orig rot pair shift slope
  constructor <;> fun_prop

lemma regular_pair (w : Cutoffs) :
    IntervalIntegrable (original p hj hv b w) volume w.a w.b ∧
    IntervalIntegrable (rotated p hj w b v) volume w.a w.b := by
  let U := Dyson.leg (mag j) b
  let G := both p hj w b hv
  have A : Bulk.Reg (X p) := fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
  have C : Bulk.Reg (Bulk.power (Δ v)) :=
    fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
  have K := U.cf
  have V := U.cv
  have F := G.cont
  have R : Bulk.Reg G.v := fun x hx => (G.second _ hx).continuousAt.continuousWithinAt
  have J : Bulk.Reg (fun x : ℝ => (x:ℂ)) := continuous_ofReal.continuousOn
  have D := C.div (J.pow 4) fun x hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  obtain ⟨B,E⟩ := pair_poly p (Δ v) _ _ _ _ _ _ (((continuousOn_const
    (c := U.k)).mul J).pow 2) A K (J.mul V) F (J.mul R)
  exact ⟨((D.mul B).mono (negInterval w.ha w.hb)).intervalIntegrable,
    ((D.mul E).mono (negInterval w.ha w.hb)).intervalIntegrable⟩

theorem endpoints (eq : mag i = mag j) (hz : i+j=0) (w : Cutoffs) (hw : w.a ≤ w.b) :
    exchange p hj hv b w - rawAt w p i j false b v =
      scaleF p b * (surface p hj w b v w.b - surface p hj w b v w.a) := by
  obtain ⟨r,s⟩ := regular_pair p hj hv b w
  rw [exchange,seven p hj w b v eq hz hw,← mul_sub,← intervalIntegral.integral_sub r s]
  have t := integral p (Dyson.leg (mag j) b) (both p hj w b hv) (mass p hv) w.ha w.hb
  refine congrArg (scaleF p b * ·) (Eq.trans ?_ t)
  apply intervalIntegral.integral_congr
  intro x _
  simp only [integrand,diff,mul_sub]
  rfl

def converted (p : Model) (j : Vec) := Common.arm p j false + extra p (mag j)

theorem account (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) (u : Bool) :
    let v := index p.m u
    let h := Flux.index_sq u p
    Join.First (fun w => exchange p hj h b w + scaleF p b * initial p hj h b w)
      (converted p j b v) := by
  let h := Flux.index_sq u p
  have r := ((Join.actual p hj false b eq hz hl u).add (upper p hj hl h b)).sub
    ((lower p hj h b).scale (scaleF p b))
  rw [mul_zero,sub_zero] at r
  apply r.change
  intro w hw
  have c := endpoints p hj h b eq hz w hw
  simp only [Common.actual,Common.ctOnly,Pi.add_apply]
  linear_combination c

theorem unit_c (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) (hc : p.c=1) (u : Bool) :
    Join.First (exchange p hj (Flux.index_sq u p) b)
      (converted p j b (index p.m u)) := by
  apply (account p hj b eq hz hl u).change
  intro w _
  rw [no_start p hj _ hc,mul_zero,add_zero]

end MWZ.Fields
