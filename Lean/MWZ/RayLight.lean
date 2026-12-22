module
public import MWZ.RayGrade
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Decay of the external BD modes. The phase of the chemical potential is bounded on the full angular sector. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {b θ φ t : ℝ} {w : Cutoffs} (h : Allowed θ φ)
def entry (θ φ : ℝ) (a : Bool) (F : ℂ → ℂ) : Entry := fun w t => F ((curve w θ φ).z a t)
lemma zNorm (a : Bool) (ht : t ∈ Icc w.a w.b) :
    ‖eta ((curve w θ φ).z a t)‖ = -t := by
  rw [coordinates,eta,norm_neg,norm_exp]
  cases a <;> simp [-Real.log_neg_eq_log,Ray.onRay,Ray.point,Real.exp_log (neg_pos.mpr (ht.2.trans_lt w.hb))]
lemma etaGrade (a : Bool) : Grade b (entry θ φ a eta) 0 := by
  apply clockSize.dominated
  intro w _ t ht
  rw [entry,zNorm a ht,norm_real,Real.norm_eq_abs,abs_of_neg (ht.2.trans_lt w.hb)]

lemma trig {y : ℝ} (l : 0≤y) (u : y≤1) :
    4/5*y ≤ Real.sin y ∧ 0 ≤ Real.cos y := by
  have p : |y| ≤ 1 := by rwa [abs_of_nonneg l]
  have a := (abs_le.mp (Real.sin_bound p)).1
  have c := (abs_le.mp (Real.cos_bound p)).1
  rw [abs_of_nonneg l] at a c
  have z : ∀ n : ℕ, y^n ≤ 1 := fun _ => pow_le_one₀ l u
  constructor
  · linarith [mul_le_mul_of_nonneg_left (z 2) l,mul_le_mul_of_nonneg_left (z 4) l]
  · linarith [z 2,z 4]

lemma Grade.zeroMul {f g : Entry} (hf : Grade b f 0) (hg : Grade b g 0) :
    Grade b (fun w t => f w t*g w t) 0 := by simpa only [zero_add] using hf.mul hg

include h
lemma phase (p : Model) (q a : Bool) (A : ℂ) : Grade b (entry θ φ a (phaseAt p q A)) 0 := by
  apply Grade.flat (C:=‖MWZ.Window.charge q A‖*Real.exp |p.l|) (by positivity)
  intro w _ t ht
  rw [entry,phaseAt,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have y := range w h ht
  have j : |((curve w θ φ).z a t).im|≤1 := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point,abs_of_nonneg y.1] using y.2.1.trans h.small
  have g : |p.l*((curve w θ φ).z a t).im| ≤ |p.l| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) j
  cases q <;> simp <;> linarith [abs_le.mp g]

lemma coupling (p : Model) (a : Bool) (S : Source) :
    Grade b (entry θ φ a (fun z => interaction p z S)) 0 := by
  have f (u : Bool) (i j : Vec) : Grade b (entry θ φ a (gg u i j)) 0 := by
    exact Grade.zeroMul (etaGrade a).sq.neg (Grade.fixed _ _)
  cases S with
  | charged q x i j =>
    cases x
    · exact phase h _ _ _ _
    · exact (phase h _ _ _ _).zeroMul (f _ _ _)
  | mixing q x =>
    cases x
    · exact phase h _ _ _ _
    · exact (phase h _ _ _ _).zeroMul (etaGrade _).neg
  | current => exact (Grade.fixed _ _).zeroMul (etaGrade _).neg
  | contact => exact phase h _ _ _ _
  | neutral => exact (Grade.fixed _ _).zeroMul (f _ _ _)

def energy (θ k : ℝ) := -(2/3)*k*θ
lemma external (a : Bool) (i : Vec) (hi : 0<mag i) :
    Grade b (entry θ φ a (fun z => exp (-I*mag i*Dyson.branchSign a*eta z))) (energy θ (mag i)) := by
  apply Grade.simple zero_le_one
  intro w hw t ht
  subst b
  obtain ⟨l,u,r,_⟩ := range w h ht
  have n := neg_pos.mpr (ht.2.trans_lt w.hb)
  have j := mul_le_mul_of_nonneg_left (trig l (u.trans h.small)).1 n.le
  have z : 2/3*θ*(w.b-t) ≤ -t*Real.sin (tilt w θ φ t) := by linarith
  rw [entry,norm_exp,one_mul,Real.exp_le_exp,coordinates]
  cases a <;> simp [-Real.log_neg_eq_log,eta,Ray.onRay,Ray.point,Dyson.branchSign,mul_re,exp_im,Real.exp_log n,energy] <;>
    linarith [mul_le_mul_of_nonneg_left z hi.le]
end MWZ.Pure
