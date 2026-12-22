module
public import MWZ.GeneralDiffTrees
/-! Summing all 98 routed contributions preserves the uniform estimate. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.Window.Split

lemma Bound.sum {M : ℕ} {d D : ℝ} {ι : Type} [Fintype ι]
    {F : ι → Cutoffs → Mom → ℝ → ℝ → ℂ} (h : ∀ i, Bound M d D (F i)) :
    Bound M d D (fun w k s e => ∑ i, F i w k s e) := by
  unfold Bound at h
  choose C a b using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => a i),?_⟩
  intro w hw k s e t m u v x y
  rw [diff_sum e (fun i => F i w k s),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun i _ => b i w hw m u v x y)

variable (M : ℕ) {θ d D : ℝ} (h : Allowed θ θ) (p : Model) (hd : 0<d)
include h hd

lemma signs (q : Bool) (i : Pick) :
    Bound M d D (fun w k s e => Sector.full w θ p k s e 0 q i) := by
  have empty : Bound M d D (fun _ _ _ _ => 0) := ⟨0,le_rfl,by intros; simp [zero_diff]⟩
  cases i with
  | a x y => exact Bound.sum (tree2 M h hd p q x y)
  | b x y => exact Bound.sum (tree3 M h hd p q x y)
  | c x y z =>
    cases z
    · exact Bound.sum (tree4 M h hd p q x y)
    · exact empty
  | _ => exact empty

theorem channel {S : List Item} (hS : S ⊆ collapsed) :
    Bound M d D (fun w k s e => Sector.sum w θ p k s e 0 S) := by
  induction S with
  | nil =>
    simp only [Sector.sum,List.map_nil,List.sum_nil]
    exact ⟨0,le_rfl,by intros; simp [zero_diff]⟩
  | cons i S ih =>
    have j := List.cons_subset.mp hS
    obtain ⟨C,c,F⟩ := signs M (D:=D) h p hd i.q i.d
    obtain ⟨D,d,G⟩ := ih j.2
    refine ⟨C+D,add_nonneg c d,?_⟩
    intro w hw k s e d m hs hs' he hd
    simp only [Sector.sum,List.map_cons,List.sum_cons,add_mul]
    erw [diff_add e (fun u => Sector.full w θ p (i.reroute k) s u 0 i.q i.d)
      (fun u => Sector.sum w θ p k s u 0 S)]
    exact (norm_add_le _ _).trans (add_le_add (F w hw (m.route j.1) hs hs' he hd)
      (G w hw m hs hs' he hd))
end MWZ.GeneralDiff
