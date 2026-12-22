module
public import MWZ.SwitchingLeaf
/-! Uniform estimates for the two switch parameters, without fixing their relative scale. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

abbrev Family := ℝ → ℝ → Entry
def Guard (B : ℝ) (f : Family) (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → ∀ t∈Icc w.a w.b,
    ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d → ‖f e d w t‖ ≤ C * Real.exp ((r+δ)*(B-t))

variable {r s : ℝ} {f g : Family}
lemma liftG {u : Entry} (h : Grade B u r) : Guard B (fun _ _ => u) r := by
  intro δ hδ
  obtain ⟨C,c,l⟩ := h δ hδ
  exact ⟨C,c,fun w hw t ht _ _ _ _ => l w hw t ht⟩

lemma Guard.mul (hf : Guard B f r) (hg : Guard B g s) :
    Guard B (fun e d w t => f e d w t*g e d w t) (r+s) := by
  intro δ hδ
  obtain ⟨C,c,z⟩ := hf _ (half_pos hδ)
  obtain ⟨D,u,y⟩ := hg _ (half_pos hδ)
  refine ⟨C*D,mul_nonneg c u,fun w hw t ht e he d hd => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (z w hw t ht e he d hd) (y w hw t ht e he d hd)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact le_of_eq (by ring_nf)

lemma Guard.add (hf : Guard B f r) (hg : Guard B g r) :
    Guard B (fun e d w t => f e d w t+g e d w t) r := by
  intro δ hδ
  obtain ⟨C,c,z⟩ := hf _ hδ
  obtain ⟨D,u,y⟩ := hg _ hδ
  refine ⟨C+D,add_nonneg c u,fun w hw t ht e he d hd => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (z w hw t ht e he d hd) (y w hw t ht e he d hd))

lemma Guard.left (hf : Guard B f 0) (hg : Guard B g s) :
    Guard B (fun e d w t => f e d w t*g e d w t) s := by simpa only [zero_add] using hf.mul hg

lemma Guard.weaken (hf : Guard B f r) (h : r ≤ s) : Guard B f s := by
  intro δ hδ
  obtain ⟨C,c,l⟩ := hf δ hδ
  refine ⟨C,c,fun w hw t ht e he d hd => (l w hw t ht e he d hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hw ▸ ht.2)))) c

lemma Guard.close (hf : Guard B f r) (h : r < 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → ∀ t∈Icc w.a w.b,
      ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d → ‖f e d w t‖ ≤ C := by
  simpa using hf _ (neg_pos.mpr h)

def wave (g : Path w) (p : Model) (j : Vec) (d : ℝ) (a : Bool) (z : ℂ) :=
  (child g p j d a true false z + child g p j d a false false z) +
  (child g p j d a true true z + child g p j d a false true z)

lemma wave_diff (g : Path w) (p : Model) (j : Vec) (d : ℝ) (a : Bool) :
    Differentiable ℂ (wave g p j d a) :=
  ((child_diff g p j d a true false).add (child_diff g p j d a false false)).add
    ((child_diff g p j d a true true).add (child_diff g p j d a false true))

lemma wave_bound (h : Allowed θ φ) (p : Model) (hj : 0<mag j) (hA : 0≤A)
    (P : Ray.profile (mag j) p.m A) (a : Bool) (B : ℝ) :
    Guard B (fun _ d w t => wave (curve w θ φ) p j d a ((curve w θ φ).z a t)) (mag j/2*θ) := by
  have single (b y : Bool) : Guard B
      (fun _ d w t => child (curve w θ φ) p j d a b y ((curve w θ φ).z a t)) (mag j/2*θ) := by
    obtain ⟨C,c,u⟩ := child_bound h p hj hA P a b y B
    intro δ hδ
    obtain ⟨D,l,z⟩ := chargeGrade (b:=B) θ (mag j) hA δ hδ
    refine ⟨C*D,mul_nonneg c l,fun w hw t ht _ _ d hd => (u w hw d hd t ht).trans ?_⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c
    have m := z w hw t ht
    rwa [norm_real,Real.norm_eq_abs,abs_of_nonneg (ok hA _ _ _ _)] at m
  exact ((single true false).add (single false false)).add
    ((single true true).add (single false true))
end MWZ.Switching
