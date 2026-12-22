module
public import MWZ.SwitchingSlope
/-! Allocate the possible growth of the later leg between the two vertices. No lower bound on a Hankel mode is required. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (h : Allowed θ φ) (p : Model) (hj : 0<mag j) (a b y : Bool)
include h hj in
lemma bad_bound (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → ∀ d : ℝ, 0≤d →
      ‖∫ t, node (curve w θ φ) b (LogPlane.mix p b d false j y) t *
        Ray.bad a (mag j) p.m ((curve w θ φ).z b t) ∂window w‖ ≤
      C * Real.exp (mag j/2*θ*(B-w.a)) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,n,r⟩ := Ray.uniform hm
  obtain ⟨C,c,u⟩ := Pure.last (b:=B) h n p b false le_rfl hj y
  refine ⟨mass B*C,mul_nonneg measureReal_nonneg c,fun w hw d hd => ?_⟩
  subst B
  rw [mul_assoc]
  apply integral_bound (mul_nonneg c (Real.exp_pos _).le)
  intro t ht
  let g := curve w θ φ
  have l : ‖Ray.bad a (mag j) p.m (g.z b t)‖ ≤
      Pure.budget w.b θ A (mag j) t * Real.exp (mag j/2*θ*(w.b-w.a)) := by
    have f := oneEnd h hm n hj (r hj) b ht
    have k : ‖Ray.bad a (mag j) p.m (g.z b t)‖ ≤
        height A t * Real.exp (mag j*θ*(w.b-t)) := by
      by_cases eq : a=b
      · subst b; exact f.2
      have m : Ray.bad a = Ray.good b := by cases a <;> cases b <;> first | rfl | contradiction
      rw [m]
      exact f.1.trans (le_mul_of_one_le_right (nn n t) (Real.one_le_exp_iff.mpr
        (mul_nonneg (mul_nonneg hj.le h.pos.le) (sub_nonneg.mpr ht.2))))
    apply k.trans
    rw [Pure.budget,mul_assoc (height A t),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (nn n _)
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left ht.1 (mul_nonneg hj.le h.pos.le)]
  have z : node g b (LogPlane.mix p b d false j y) t =
      exp (d*eta (g.z b t)) * node g b (LogPlane.mix p b 0 false j y) t := by
    simp only [node,LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  rw [norm_mul,z,norm_mul]
  apply (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (contracting h b hd ht))
    l (norm_nonneg _) (norm_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (u w rfl t ht) (Real.exp_pos _).le

def pastOnly (θ φ : ℝ) (a : Bool) (f : ℝ → Cutoffs → ℂ → ℂ) : Family :=
  fun _ d w t => if w.a≤2*w.b ∧ t=w.a then deriv (f d w) ((curve w θ φ).z a w.a) else 0

include h hj in
lemma past_child (B : ℝ) :
    Guard B (pastOnly θ φ a (fun d w => child (curve w θ φ) p j d a b y)) (mag j/2*θ) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  obtain ⟨K,k,g⟩ := start_mode hj hm h
  obtain ⟨C,c,s⟩ := bad_bound h p hj a b y B
  intro δ hδ
  obtain ⟨D,u,r⟩ := chargeGrade (b:=B) θ (mag j) k δ hδ
  refine ⟨C*D,mul_nonneg c u,fun w hw t ht _ _ d hd => ?_⟩
  rw [pastOnly]
  split
  · rename_i i
    obtain ⟨le,rfl⟩ := i
    rw [initial_integral _ ht.2,norm_mul]
    apply (mul_le_mul (g a w le) (s w hw d hd) (norm_nonneg _) (nn k _)).trans
    rw [mul_left_comm,mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ c
    have t := r w hw w.a ht
    rwa [norm_real,Real.norm_eq_abs,abs_of_nonneg (ok k _ _ _ _)] at t
  · rw [norm_zero]
    positivity

include h hj in
lemma past_wave (B : ℝ) :
    Guard B (pastOnly θ φ a (fun d w => wave (curve w θ φ) p j d a)) (mag j/2*θ) := by
  have t := past_child h p hj a
  have q := ((t true false B).add (t false false B)).add ((t true true B).add (t false true B))
  convert q using 1
  funext e d w u
  simp only [pastOnly]
  split
  · let g := curve w θ φ
    have f := child_diff g p j d a
    have l (y : Bool) := ((f true y (g.z a w.a)).hasDerivAt.add (f false y (g.z a w.a)).hasDerivAt)
    exact ((l false).add (l true)).deriv
  · simp
end MWZ.Switching
