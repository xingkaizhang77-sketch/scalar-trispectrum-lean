module
public import MWZ.InclinePaper
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Entire continuation of the free field in logarithmic time by successive integration. The two components are the field and its Euler derivative. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

abbrev State := ℂ × ℂ
def act (z : ℂ) (x : State) : State := (x.2,3*x.2-z*x.1)
lemma act_sub (z : ℂ) (x y : State) : act z x - act z y = act z (x-y) := by
  ext <;> simp [act]; ring
lemma act_le (z : ℂ) (x : State) : ‖act z x‖ ≤ (3+‖z‖)*‖x‖ := by
  rw [Prod.norm_def (act _ _),max_le_iff]
  constructor
  · exact (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg z]))
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,add_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le x) (by norm_num))
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg z))

open scoped Classical in
def prim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) : ℂ → E :=
  if h : Differentiable ℂ f then (h.isExactOn_univ.with_val_at 0 0).choose else fun _ => 0

lemma zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : Differentiable ℂ f) : prim f 0 = 0 := by
  rw [prim,dite_eq_left hf]
  exact (hf.isExactOn_univ.with_val_at 0 0).choose_spec.1

lemma primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : Differentiable ℂ f) (x : ℂ) :
    HasDerivAt (prim f) (f x) x := by
  rw [prim,dite_eq_left hf]
  exact (hf.isExactOn_univ.with_val_at 0 0).choose_spec.2 x (mem_univ _)

def iterate (V : ℂ → ℂ) (p : State) : ℕ → ℂ → State
  | 0 => fun _ => 0
  | n+1 => fun w => p + prim (fun z => act (V z) (iterate V p n z)) w

variable {V : ℂ → ℂ} (d : Differentiable ℂ V) (p : State)
include d

lemma entire (n : ℕ) : Differentiable ℂ (iterate V p n) := by
  induction n with
  | zero => simp only [iterate]; exact differentiable_const _
  | succ n ih =>
    have e : Differentiable ℂ (fun z => act (V z) (iterate V p n z)) :=
      ih.snd.prodMk ((ih.snd.const_mul 3).sub (d.mul ih.fst))
    simp only [iterate]
    exact (differentiable_const p).add (fun z => (primitive e z).differentiableAt)
lemma field (n : ℕ) : Differentiable ℂ (fun z => act (V z) (iterate V p n z)) :=
  (entire d p n).snd.prodMk (((entire d p n).snd.const_mul 3).sub (d.mul (entire d p n).fst))

lemma anchor (n : ℕ) : iterate V p (n+1) 0 = p := by
  simp only [iterate,zero (field d p n),add_zero]

lemma step (n : ℕ) (z : ℂ) :
    HasDerivAt (iterate V p (n+1)) (act (V z) (iterate V p n z)) z := by
  rw [iterate]
  exact (primitive (field d p n) z).const_add p

end MWZ.LogPlane
