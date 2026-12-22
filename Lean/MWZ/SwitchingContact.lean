module
public import MWZ.SwitchingCurrent
/-! Uniform estimate for the extra source term caused by switching the inner mixing vertex. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (h : Allowed θ φ) (a : Bool)
include h in
lemma factor_grade (B v : ℝ) :
    Guard B (fun e _ => Pure.entry θ φ a (factor e v)) 0 := by
  have c : Guard B (fun e _ => Pure.entry θ φ a (fun z => exp (e*eta z))) 0 := by
    intro δ hδ
    refine ⟨1,zero_le_one,fun w hw t ht e he _ _ => (contracting h a he.1 ht).trans ?_⟩
    rw [one_mul,Real.one_le_exp_iff,zero_add,← hw]
    exact mul_nonneg hδ.le (sub_nonneg.mpr ht.2)
  have g := c.left (liftG (power_grade h a (z:=Δ v-3) (by norm_num [Δ,ix])))
  simpa only [factor,Pure.entry,neg_one_mul] using! (liftG (Grade.fixed B (-1))).left g

variable (p : Model) (hj : 0<mag j) (v : ℝ)
include h hj in
lemma drive_grade (B : ℝ) :
    Guard B (fun _ _ => Pure.entry θ φ a (fun z =>
      Fields.drive p (exp (-ix p.l*z)) (LogPlane.lamp a j false z) (eta z*LogPlane.lamp a j true z)))
        (Pure.energy θ (mag j)) := by
  have K := liftG (Pure.lamp (b:=B) h a j false hj)
  have R := (liftG (etaGrade (b:=B) (θ:=θ) (φ:=φ) a)).left (liftG (Pure.lamp h a j true hj))
  have X := liftG (power_grade (B:=B) h a (z := -ix p.l) (by simp [ix]))
  have F := X.left (((liftG (Grade.fixed B (I*p.α))).left K).add
    ((liftG (Grade.fixed B (2*(1-p.c)*p.l*p.BG))).left R))
  unfold Pure.entry
  simpa only [Fields.drive,Pure.entry,div_eq_mul_inv,add_zero] using
    F.mul (liftG (Grade.fixed B (p.Λ:ℂ)⁻¹))

include h hj in
theorem uniform_source (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → w.a≤w.b → ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d →
      ‖trace (curve w θ φ) a (mismatch p a v e d j)‖ ≤ d*C := by
  have q := (((factor_grade h a B v).left (liftG (Grade.fixed B (2*I*p.Λ)))).left
    (liftG (Pure.lamp h a j false hj))).mul (drive_grade h a p hj B)
  have r := (liftG (jac_grade h a B)).left ((liftG (etaGrade (b:=B) a (θ:=θ) (φ:=φ))).left q)
  obtain ⟨L,c,u⟩ := r.close ((rates h hj).2.trans_lt (rates h hj).1)
  refine ⟨mass B*(2*L),mul_nonneg measureReal_nonneg (by positivity),fun w hw le e he d hd => ?_⟩
  subst B
  unfold trace
  rw [← Path.change_var _ _ le, mul_left_comm d]
  apply integral_bound (by positivity)
  intro t ht
  let z := (curve w θ φ).z a t
  have f := contracting h a hd ht
  rw [norm_exp,Real.exp_le_one_iff] at f
  have k : ‖1-exp (d*eta z)‖ ≤ 2*(d*‖eta z‖) := by
    rw [norm_sub_rev]
    simpa only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using! Pure.exp_gap f
  have l := u w rfl t ht e he d hd
  simp only [Pure.entry,norm_mul] at l
  simp only [mismatch,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k
    (by positivity)) (norm_nonneg _)).trans
  unfold z
  convert mul_le_mul_of_nonneg_left l (by positivity : 0≤d*2) using 1 <;> ring
end MWZ.Switching
