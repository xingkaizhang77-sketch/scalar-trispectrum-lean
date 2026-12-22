module
public import MWZ.EvenMask
/-! Joint limits of all regular later attachments. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late
def row (ha : a < 0) (e : ℝ) (G : Weight n) (r : Fin n) (x : ℝ × ℝ) :=
  against (R a x) (Tilt.tilt e G) r (val p q hi hj ha x)

lemma parts (ha : a < 0) (G : Weight n) (r : Fin n) (x : ℝ × ℝ) :
    row p q hi hj ha e G r x =
      ∑ u, test p q u hi hj ha e (mask G r u) r x := by
  simp only [row,test,against,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases b : s r <;> simp [Tilt.tilt,mask,b]

lemma separate (ha : a<0) (eq : mag i = mag j)
    (G : Weight n) (r : Fin n) (g : ∀ w, acceptable w G)
    (hg : ∀ u, Integrable (Tilt.signed e 0 (mask G r u) r) (Window.base Tilt.allTime n)) :
    Tendsto (row p q hi hj ha e G r) joint (𝓝 0) := by
  have v := tendsto_finsetSum Finset.univ
    (fun u _ => common p q u hi hj ha eq r (fun w => mask_reg w u r (g w)) (hg u))
  simp only [Finset.sum_const_zero] at v
  exact v.congr (fun x => (parts p q hi hj ha G r x).symm)

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
variable (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
def tag (ha : a < 0) (k l : Vec) (e : ℝ) (z : Tag) (x : ℝ × ℝ) :=
  Tilt.sumEnd p q k l (fun _ G r => row p q hi hj ha e G r x) z

include hk hl eq he he' in
lemma regular_tag (z : Tag) (hz : z ≠ .inl none) :
    Tendsto (tag p q hi hj ha k l e z) joint (𝓝 0) := by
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
  · exact separate p q hi hj ha eq _ 0 (fun w => direct_reg w p k l (!q) (some y))
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (direct_reg w p k l (!q) (some y))) c
        (fun _ => single (!q) u P hd hD b₁ b₂ y))
  · exact separate p q hi hj ha eq _ 0 (fun w => mix_reg w p k l hl (!q) y)
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (mix_reg w p k l hl (!q) y)) b
        (fun _ => double (!q) u P hd hD b₁ b₂ y))
  · exact separate p q hi hj ha eq _ 0 (fun w => mix_reg w p l k hk (!q) y)
      (fun u => Tilt.abs_moment he he'
        (fun w => mask_reg w u 0 (mix_reg w p l k hk (!q) y)) b
        (fun _ => double (!q) u P hd hD b₂ b₁ y))

include hk hl eq he he' in
lemma diagonal :
    Tendsto (test p q u hi hj ha e (Split.direct p k l (!q) none) 0) joint (𝓝 0) := by
  obtain ⟨P⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have b₁ : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  have g := fun w => direct_reg w p k l (!q) none
  exact common p q u hi hj ha eq 0 g (Tilt.abs_moment he he' g
    (Tilt.arm_degrees P d D).1 (fun _ => Tilt.single P hd hD b₁ b₂ (!q) 0 none))

end MWZ.Even
