module
public import MWZ.ShoreMove
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Close both mixing placements and all differentiated direct vertices before separating the two hard scales. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable {n : ℕ} {δ : ℝ} (hd : 0<δ) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (p : Model) (q : Bool) (F : ℝ → Weight n)
    (hs : ∀ h, 0<h → Scaled p q h (F h) G)

variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
def combined (b h δ : ℝ) (G : Weight n) (j : Fin n) :=
  Tie.remainder p k l q (h*b) (δ/h) G j + pairEnd p hl eq q (h*b) (δ/h) G j

include hd hg u hs in
lemma seven (g : regular G j δ) :
    Good (fun x : ℝ × ℝ => combined p q hl eq x.2 x.1 δ (F x.1) j / (x.1:ℂ)^(9/2:ℂ)) := by
  have e {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y : Bool) :=
    cells hd hg u j p q F hs
      (fun i b t => OpenEnd.edge (b:=t) p hl eq q y b (index p.m i) true)
      (fun _ _ => mixed p hl eq q y _ _) g
  have r := cells hd hg u j p q F hs
    (fun i b => residue3 p q b (index p.m i) k l)
    (fun i b => direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p))) g
  simp only [combined,add_div,pairEnd,Finset.sum_div]
  exact r.add ((sum (e (eq.symm ▸ hl) eq.symm)).add (sum (e hl eq)))

variable {s t : Vec} (ss : 0<mag s) (st : 0<mag t) (hd' : δ≤1)
def tail (s t : Vec) (δ : ℝ) (z : Order.Tag) (x : ℝ × ℝ) :=
  Tie.rest p hl eq q (x.1*x.2) (δ/x.1) (Mean.up x.1 s) (Mean.up x.1 t) z / (x.1:ℂ)^(9/2:ℂ)

open MWZ.Window.Late
include ss st hd hd' in
theorem regular_tag (z : Order.Tag) (hz : z ≠ .inl none) :
    Good (tail p q hl eq s t δ z) := by
  obtain ⟨P⟩ := available p
  let d := min (mag s) (mag t)
  let D := max (mag s) (mag t)
  have hd₀ : 0<d := lt_min ss st
  have hD : 0<D := ss.trans_le (le_max_left _ _)
  have b₁ : Band d D s := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D t := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees P d D
  have h1 : δ/2≤1 := by linarith
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) (i : Band d D s) (j : Band d D t) :=
    seven hd (fun W => mix_reg W p s t ht (!q) y) (mixed_growth p ht hs (!q) y) 0
      p q (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t' (v 0) (v 1)) hl eq
      (fun r => Tilt.abs_moment (half_pos hd) h1
        (fun W => Even.mask_reg W r 0 (mix_reg W p s t ht (!q) y)) b
        (fun _ => Even.double (!q) r P hd₀ hD i j y))
  rcases z with (_|y)|⟨_|_,y⟩
  · exact False.elim (hz rfl)
  · exact seven hd (fun W => direct_reg W p s t (!q) (some y)) (direct_growth p st ss (!q) (some y))
      0 p q (fun h => Split.direct p (Mean.up h s) (Mean.up h t) (!q) (some y))
      (fun _ hh a t' v => Mean.direct p hh ss st (!q) (some y) a t' (v 0)) hl eq
      (fun r => Tilt.abs_moment (half_pos hd) h1
        (fun W => Even.mask_reg W r 0 (direct_reg W p s t (!q) (some y))) c
        (fun _ => Even.single (!q) r P hd₀ hD b₁ b₂ y))
  · exact m ss st y b₁ b₂
  · exact m st ss y b₂ b₁
end MWZ.Shore
