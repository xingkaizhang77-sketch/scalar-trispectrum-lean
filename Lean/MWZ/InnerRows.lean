module
public import MWZ.InnerCommon
/-! Existence for the entire regular complement of the strip term. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Order MWZ.Span MWZ.Spectrum MWZ.Wedge MWZ.Even
variable (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
variable {G : Weight n}

open MWZ.Window.Late
lemma sum {ι : Type} (s : Finset ι) (G : ι → Wave) (f : ∀ i ∈ s, has (G i)) :
    has (fun b => ∑ i ∈ s, G i b) :=
  ⟨_,tendsto_finsetSum s fun i hi => (f i hi).out⟩
lemma separate (ha : a<0) (eq : mag i = mag j)
    (G : Weight n) (r : Fin n) (g : ∀ w, acceptable w G)
    (hg : ∀ u, Integrable (Tilt.signed e 0 (mask G r u) r) (Window.base Tilt.allTime n)) :
    finishes (row p q hi hj ha e G r) := by
  have m (u : Bool) := Inner.common p q u hi hj ha eq r (fun w => mask_reg w u r (g w)) (hg u)
  unfold finishes at *
  filter_upwards [m true,m false] with h h1 h2
  simp only [parts,Fintype.sum_bool]
  exact h1.add h2

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
variable (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
include hk hl eq he he' in
lemma regular_tag (z : Tag) (hz : z ≠ .inl none) :
    finishes (tag p q hi hj ha k l e z) := by
  obtain ⟨P⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have b₁ : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees P d D
  rcases z with (_|y)|⟨_|_,y⟩
  · exact False.elim (hz rfl)
  · exact Inner.separate p q hi hj ha eq _ 0 (fun w => direct_reg w p k l (!q) (some y))
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (direct_reg w p k l (!q) (some y))) c
        (fun _ => Even.single (!q) u P hd hD b₁ b₂ y))
  · exact Inner.separate p q hi hj ha eq _ 0 (fun w => mix_reg w p k l hl (!q) y)
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (mix_reg w p k l hl (!q) y)) b
        (fun _ => Even.double (!q) u P hd hD b₁ b₂ y))
  · exact Inner.separate p q hi hj ha eq _ 0 (fun w => mix_reg w p l k hk (!q) y)
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (mix_reg w p l k hk (!q) y)) b
        (fun _ => Even.double (!q) u P hd hD b₂ b₁ y))

include hk hl eq he he' in
lemma diagonal :
    finishes (test p q u hi hj ha e (Split.direct p k l (!q) none) 0) := by
  obtain ⟨P⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have b₁ : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  have g := fun w => direct_reg w p k l (!q) none
  exact Inner.common p q u hi hj ha eq 0 g (Tilt.abs_moment he he' g
    (Tilt.arm_degrees P d D).1 (fun _ => Tilt.single P hd hD b₁ b₂ (!q) 0 none))


include hk hl eq he he' in
theorem rest :
    finishes (fun x => (∑ z : Tag, tag p q hi hj ha k l e z x) -
      stripRow p q hi hj ha k l e x) := by
  classical
  let U := Finset.univ.erase (Sum.inl none : Tag)
  have f : ∀ᶠ h : ℝ in pos0, ∀ z ∈ U,
      has (fun b => tag p q hi hj ha k l e z (h,b)) := by
    rw [eventually_all_finset]
    exact fun z hz => Inner.regular_tag p q hi hj hk hl ha eq he he' z (Finset.mem_erase.mp hz).1
  unfold finishes
  filter_upwards [f,Inner.diagonal p q false hi hj hk hl ha eq he he',self_mem_nhdsWithin] with h fh d hh
  have m := Inner.sum U (fun z b => tag p q hi hj ha k l e z (h,b)) fh
  apply (m.add d).same
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← strip_row p q hi hj ha (x:=(h,b)) eq ⟨hh,hb⟩ k l,← Even.bare,← Even.split_none,← add_sub_assoc]
  exact congrArg (fun y => y - _) (Finset.sum_erase_add _ _ (Finset.mem_univ (.inl none : Tag)))
end MWZ.Inner
