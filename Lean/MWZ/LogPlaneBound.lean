module
public import MWZ.LogPlaneStep
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Factorial bound along a segment. Applied both to successive increments and to the error against a real-time solution. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

def rate (M L : ℝ) (n : ℕ) (t : ℝ) := M * (L*t)^n / n.factorial

theorem estimate (M L : ℝ) (U : ℕ → ℝ → State) (D : ℕ → ℝ → State)
    (zero : ∀ n, U (n+1) 0 = 0)
    (der : ∀ n t, HasDerivAt (U (n+1)) (D n t) t)
    (cont : ∀ n, Continuous (D n)) (first : ∀ t ∈ Icc (0:ℝ) 1, ‖U 0 t‖ ≤ M)
    (bd : ∀ n t, t ∈ Icc (0:ℝ) 1 → ‖D n t‖ ≤ L*‖U n t‖) (hl : 0≤L) (n : ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖U n t‖ ≤ rate M L n t := by
  induction n with
  | zero => simpa [rate] using first
  | succ n ih =>
    intro t ht
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => der n x) ((cont n).intervalIntegrable (0:ℝ) t)
    rw [zero,sub_zero] at e
    rw [← e]
    let R := L*M*L^n / n.factorial
    apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => R*x^n)
      ht.1 _ ((by fun_prop : Continuous (fun x : ℝ => R*x^n)).intervalIntegrable _ _)).trans
    · rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero]
      unfold R rate
      rw [Nat.factorial_succ]
      push_cast
      apply le_of_eq
      field_simp
      ring
    apply Eventually.of_forall
    intro x hx
    have d : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans ht.2⟩
    apply ((bd n x d).trans (mul_le_mul_of_nonneg_left (ih x d) hl)).trans
    unfold R rate
    apply le_of_eq
    ring

def along (x : ℂ) (t : ℝ) := (t:ℂ)*x
lemma line (x : ℂ) (t : ℝ) : HasDerivAt (along x) x t := by
  simpa using! (dreal t).mul_const x
lemma bound (x : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖along x t‖ ≤ ‖x‖ := by
  rw [along,norm_mul,norm_real,Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg x) ht.2

variable {V : ℂ → ℂ} (d : Differentiable ℂ V) (p : State)
def diff (V : ℂ → ℂ) (p : State) (n : ℕ) (x : ℂ) :=
  iterate V p (n+1) x - iterate V p n x

include d in
lemma deriv (n : ℕ) (x : ℂ) :
    HasDerivAt (diff V p (n+1)) (act (V x) (diff V p n x)) x := by
  simpa only [diff,act_sub] using! (step d p (n+1) x).sub (step d p n x)

include d in
lemma first (x : ℂ) : diff V p 0 x = p := by
  have h : prim (fun z => act (V z) (iterate V p 0 z)) x = 0 := by
    let F := fun z => act (V z) (iterate V p 0 z)
    have c : ∀ z, HasDerivAt (prim F) 0 z := fun z => by
      simpa only [F,iterate,act,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,
        Prod.mk_zero_zero] using (primitive (field d p 0) z)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
      (c (along x t)).scomp t (line x t))
        (intervalIntegrable_const (a := (0:ℝ)) (b := 1))
    simp only [intervalIntegral.integral_const,smul_zero,Function.comp_apply,show along x 1 = x by simp [along],
      show along x 0 = 0 by simp [along],F,zero (field d p 0),sub_zero] at e
    exact e.symm
  unfold diff
  simp only [iterate] at h ⊢
  rw [h,add_zero,sub_zero]
end MWZ.LogPlane
