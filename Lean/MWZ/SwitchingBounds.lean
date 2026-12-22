module
public import MWZ.SwitchingParts
/-! Bounds for all factors on the outer contour including the Jacobian and the late power. -/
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
lemma power_grade {z : ℂ} (hz : z.re ≤ 0) :
    Grade B (Pure.entry θ φ a (fun x => exp (z*x))) 0 := by
  apply Grade.flat (C:=Real.exp (z.re * Real.log (-B)+|z.im|)) (Real.exp_pos _).le
  intro w hw t ht
  subst B
  rw [Pure.entry,norm_exp,Real.exp_le_exp,mul_re]
  have y := Pure.range w h ht
  have m : |((curve w θ φ).z a t).im|≤1 := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point,abs_of_nonneg y.1] using y.2.1.trans h.small
  have n : ((curve w θ φ).z a t).re = Real.log (-t) := by
    rw [coordinates]; cases a <;> simp [Ray.onRay,Ray.point]
  rw [n]
  have l : |z.im*((curve w θ φ).z a t).im| ≤ |z.im| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) m
  linarith [(abs_le.mp l).1,mul_le_mul_of_nonpos_left
    (Real.log_le_log (neg_pos.mpr w.hb) (neg_le_neg ht.2)) hz]

include h in
lemma cover_grade (B v : ℝ) :
    Guard B (fun e _ => Pure.entry θ φ a (cover e v)) 0 := by
  have c : Guard B (fun e _ => Pure.entry θ φ a (fun z => exp (e*eta z))) 0 := by
    intro δ hδ
    refine ⟨1,zero_le_one,fun w hw t ht e he _ _ => (contracting h a he.1 ht).trans ?_⟩
    rw [one_mul,Real.one_le_exp_iff,zero_add,← hw]
    exact mul_nonneg hδ.le (sub_nonneg.mpr ht.2)
  exact c.left (liftG (power_grade h a (z:=Δ v-2) (by norm_num [Δ,ix])))

lemma eps_grade (B : ℝ) : Guard B (fun e _ _ _ => (e:ℂ)) 0 := by
  intro δ hδ
  refine ⟨1,zero_le_one,fun w hw t ht e he _ _ => ?_⟩
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg he.1,one_mul]
  apply he.2.trans
  rw [Real.one_le_exp_iff,zero_add,← hw]
  exact mul_nonneg hδ.le (sub_nonneg.mpr ht.2)

include h in
lemma jac_grade (B : ℝ) : Grade B (fun w t => (curve w θ φ).jac a t) 0 := by
  have c : Grade B (fun w t => (curve w θ φ).jac a t *
      ((eta ((curve w θ φ).z a t))^3)⁻¹) 0 :=
    Grade.flat (by norm_num : (0:ℝ) ≤ 3) (fun _ _ _ ht => jac h a ht)
  have z := etaGrade (θ:=θ) (φ:=φ) (b:=B) a
  have r := c.zeroMul (z.sq.zeroMul z)
  simpa only [Pure.entry,← pow_succ,show (2+1:ℕ)=3 from rfl, mul_assoc,inv_mul_cancel₀
    (pow_ne_zero 3 (neg_ne_zero.mpr (exp_ne_zero _))),mul_one,eta] using r

def growth (θ : ℝ) (j : Vec) := Pure.energy θ (mag j) + mag j/2*θ

include h in
lemma rates (hj : 0<mag j) :
    growth θ j < 0 ∧ Pure.energy θ (mag j)+Pure.energy θ (mag j) ≤ growth θ j := by
  unfold growth Pure.energy
  constructor <;> linarith [mul_pos hj h.pos]

variable (p : Model) (hj : 0<mag j) (hA : 0≤A) (P : Ray.profile (mag j) p.m A)

def eval (θ φ : ℝ) (a : Bool) (f : ℝ → ℝ → Cutoffs → ℂ → ℂ) : Family :=
  fun e d w t => f e d w ((curve w θ φ).z a t)

include h hj hA P in
lemma end_grade (B v : ℝ) :
    Guard B (eval θ φ a (fun e d w => edgeTerm p a j e v (wave (curve w θ φ) p j d a)))
      (growth θ j) := by
  exact (((cover_grade h a B v).left (liftG (Grade.fixed B (2*I*p.Λ)))).left
    (liftG (Pure.lamp h a j false hj))).mul (wave_bound h p hj hA P a B)

include h hj hA P in
lemma body_grade (B v : ℝ) :
    Guard B (eval θ φ a (fun e d w => reduced p a j e v (wave (curve w θ φ) p j d a)))
      (growth θ j) := by
  have l := liftG (Pure.lamp (b:=B) h a j false hj)
  have u := liftG (etaGrade (b:=B) (θ:=θ) (φ:=φ) a)
  have r := u.left (liftG (Pure.lamp h a j true hj))
  have q := ((liftG (Grade.fixed B (2*Δ v-2))).add ((eps_grade B).left u)).left l
  have m := (liftG (Grade.fixed B (2*I*p.Λ))).left
    ((q.add r).mul (wave_bound h p hj hA P a B))
  have x := liftG (power_grade (B:=B) h a (z := -ix p.l) (by simp [ix]))
  have n := ((liftG (Grade.fixed B (p.BG*(Δ v+ix p.l)))).left x).left
    ((l.mul l).weaken (rates h hj).2)
  exact (cover_grade h a B v).left (m.add n)
end MWZ.Switching
