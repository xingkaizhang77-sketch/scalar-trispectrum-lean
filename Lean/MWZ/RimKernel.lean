module
public import MWZ.RimLine
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {s L : ℝ} {n : ℕ}
def raw (m s : ℝ) (G : Split.Weight n) (i j : Fin n) (t : Times n) :=
  ∑ a : Signs n, G a t * rline (mode s m) (t i) (t j) (a i) (a j)

lemma kernelA (p : Model) (k : Mom) (q : Bool) (e f : Option Bool) (t : Times 2) :
    raw p.m s (weightA p k q e f) 0 1 t =
      4*coupled p.m s (t 0) (t 1) (Window.Late.direct p q e (k 0) (k 1) (t 0))
        (Window.Late.direct p (!q) f (k 2) (k 3) (t 1)) := by
  unfold raw coupled
  rw [split2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [weightA,Window.Late.direct,rline]
  ring
lemma kernelB (p : Model) (k : Mom) (q : Bool) (e : Option Bool) (f : Bool) (t : Times 3) :
    raw p.m s (weightB p k q e f) 0 1 t =
      2*coupled p.m s (t 0) (t 1) (Window.Late.direct p q e (k 0) (k 1) (t 0))
        (half p.m (mag (k 3)) (t 1) (t 2) (mid p (k 2) (t 1)) (Window.Late.mix p (!q) f (k 3) (t 2))) := by
  unfold raw coupled half
  rw [split3]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp [weightB,Window.Late.direct,mid,Window.Late.mix,prop,Dline,rline]
  ring
lemma kernelC (p : Model) (k : Mom) (q e f : Bool) (t : Times 4) :
    raw p.m s (weightC p k q e f) 0 1 t =
      coupled p.m s (t 0) (t 1)
        (half p.m (mag (k 1)) (t 0) (t 2) (mid p (k 0) (t 0)) (Window.Late.mix p q e (k 1) (t 2)))
        (half p.m (mag (k 3)) (t 1) (t 3) (mid p (k 2) (t 1)) (Window.Late.mix p (!q) f (k 3) (t 3))) := by
  unfold raw coupled half
  rw [split4]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [weightC,mid,Window.Late.mix,prop,Dline,rline]
  left; ring


def Major (L m s C : ℝ) (F : Split.Weight n) (i j : Fin n) :=
  ∀ t : Times n, (∀ u, t u ∈ Ico (-L) 0) →
    ‖t‖^2*‖raw m s F i j t‖ ≤ C*majorant L t

lemma max_coord [NeZero n] (t : Times n) : ∃ j, ‖t‖ = ‖t j‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖t i‖) Finset.univ_nonempty
  exact ⟨i,le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _))) (norm_le_pi_norm t i)⟩

end MWZ.Rim
