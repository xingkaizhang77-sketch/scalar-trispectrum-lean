module
public import MWZ.RayCost
public import MWZ.SpanMeasure
/-! Uniform control of the exact SK leaf on a tilted window. The inner switch can tend to zero independently of the outer one. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

def mass (B : ℝ) := (Span.past B).real univ

lemma integral_bound {C : ℝ} {f : ℝ → ℂ} (hc : 0≤C)
    (hf : ∀ t ∈ Icc w.a w.b, ‖f t‖ ≤ C) :
    ‖∫ t, f t ∂window w‖ ≤ mass w.b * C := by
  have := Span.total w.hb
  have g : (Span.past w.b).restrict (Icc w.a w.b) = window w := by
    rw [Span.past,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict_of_subset
      (show Icc w.a w.b ⊆ Iic w.b from fun _ u => u.2)]
    rfl
  rw [← g]
  apply (norm_integral_le_of_norm_le (integrable_const C)
    ((ae_restrict_mem measurableSet_Icc).mono hf)).trans
  rw [integral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  rw [Measure.real,Measure.restrict_apply_univ]
  exact measureReal_mono (subset_univ _)

variable (h : Allowed θ φ)
include h in
lemma contracting (a : Bool) (hd : 0≤d) (ht : t ∈ Icc w.a w.b) :
    ‖exp (d*eta ((curve w θ φ).z a t))‖ ≤ 1 := by
  obtain ⟨l,y,_,_⟩ := Pure.range w h ht
  rw [norm_exp,Real.exp_le_one_iff,Sector.sw_re]
  have c : 0 ≤ Real.cos ((curve w θ φ).z a t).im := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point] using (trig l (y.trans h.small)).2
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Real.exp_pos _).le) c

def child (g : Path w) (p : Model) (j : Vec) (d : ℝ) (a b y : Bool) :=
  answer a b (mag j) p.m (LogPlane.mix p b d false j y).f (g.z b w.a) (g.z b w.b)

lemma child_diff (g : Path w) (p : Model) (j : Vec) (d : ℝ) (a b y : Bool) :
    Differentiable ℂ (child g p j d a b y) :=
  answer_diff _ _ _ _ (LogPlane.mix p b d false j y).diff _ _

variable (p : Model) (hj : 0<mag j) (hA : 0≤A) (P : Ray.profile (mag j) p.m A)
include h hj hA P in
lemma child_bound (a b y : Bool) (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → ∀ d : ℝ, 0≤d → ∀ t ∈ Icc w.a w.b,
      ‖child (curve w θ φ) p j d a b y ((curve w θ φ).z a t)‖ ≤
        C * budget B θ A (mag j) t := by
  obtain ⟨C,c,u⟩ := Pure.last (b:=B) h hA p b false le_rfl hj y
  refine ⟨mass B*C,mul_nonneg measureReal_nonneg c,fun w hw d hd t ht => ?_⟩
  subst B
  unfold child
  rw [← leaf_eval _ _ _ _ _ (LogPlane.mix p b d false j y).diff ht,leaf,mul_assoc (mass _)]
  apply integral_bound (mul_nonneg c (ok hA _ _ _ _))
  intro x hx
  let g := curve w θ φ
  have r : g.jac b x * (LogPlane.mix p b d false j y).f (g.z b x) =
      exp (d*eta (g.z b x)) * node g b (LogPlane.mix p b 0 false j y) x := by
    simp only [node,LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  rw [← mul_assoc,r,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (contracting h b hd hx))
    (line_bound h (Action.mu_pos p.principal).ne' hA hj P a b ht hx)
    (norm_nonneg _) (norm_nonneg _)).trans
  rw [mul_comm (budget _ _ _ _ t),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (u w rfl x hx) (ok hA _ _ _ _)
end MWZ.Switching
