module
public import MWZ.MomentTree2
public import MWZ.MomentTree3
public import MWZ.MomentTree4
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ d : ℝ} {n : ℕ}
lemma diff_add (f g : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    diff d (fun z => f z+g z) n x = diff d f n x + diff d g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff,ih];abel

lemma diff_mul (a : ℂ) (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    diff d (fun z => a*f z) n x = a*diff d f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff,ih,mul_sub]

lemma diff_zero (n : ℕ) (x : ℝ) : diff d (fun _ => 0) n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff,ih,sub_zero]

lemma Quote.zero : Quote κ L n (fun _ _ _ _ _ _ => 0) := by
  exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp [diff_zero]⟩

lemma Quote.add {F G : Cutoffs → Mom → ℝ → ℝ → Axis → ℝ → ℂ}
    (f : Quote κ L n F) (g : Quote κ L n G) :
    Quote κ L n (fun w k s h dir d => F w k s h dir d + G w k s h dir d) := by
  obtain ⟨C,c,b⟩ := f
  obtain ⟨D,z,u⟩ := g
  refine ⟨C+D,add_nonneg c z,?_⟩
  intro w k s h d dir M y j hd
  rw [diff_add,mul_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (b dir M y j hd) (u dir M y j hd))

lemma Quote.sum {α : Type} [Fintype α] {F : α → Cutoffs → Mom → ℝ → ℝ → Axis → ℝ → ℂ}
    (f : ∀ a, Quote κ L n (F a)) :
    Quote κ L n (fun w k s h dir d => ∑ a, F a w k s h dir d) := by
  classical
  generalize (Finset.univ : Finset α) = X
  induction X using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Quote.zero (κ:=κ) (L:=L) (n:=n))
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (f a).add ih

variable (ht : Allowed θ θ) (p : Model) (n : ℕ)
include ht
theorem graph (q : Bool) (i : Pick) :
    Quote κ L n (fun w k s h dir d => Sector.full w θ p k s (dir.first d) (dir.extra h d) q i) := by
  cases i with
  | a x y => exact Quote.sum (graph2 ht p n q x y)
  | b x y => exact Quote.sum (graph3 ht p n q x y)
  | c x y z =>
    cases z
    · exact Quote.sum (graph4 ht p n q x y)
    exact Quote.zero
  | _ => exact Quote.zero

theorem channel {S : List Item} (hs : S ⊆ collapsed) :
    Quote κ L n (fun w k s h dir d => Sector.sum w θ p k s (dir.first d) (dir.extra h d) S) := by
  induction S with
  | nil => simpa only [Sector.sum,List.map_nil,List.sum_nil] using (Quote.zero (κ:=κ) (L:=L) (n:=n))
  | cons i S ih =>
    have j := List.cons_subset.mp hs
    obtain ⟨C,c,u⟩ := graph (κ:=κ) (L:=L) ht p n i.q i.d
    have y : Quote κ L n (fun w k s h dir d => Sector.full w θ p (i.reroute k) s (dir.first d) (dir.extra h d) i.q i.d) := by
      refine ⟨C,c,?_⟩
      intro w k s h d dir m y l z
      exact u dir (m.routing j.1) y l z
    simpa only [Sector.sum,List.map_cons,List.sum_cons] using y.add (ih j.2)
end MWZ.Moment

