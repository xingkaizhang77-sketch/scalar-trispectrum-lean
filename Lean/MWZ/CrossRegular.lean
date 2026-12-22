module
public import MWZ.CrossCells
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (Ready grouped row cell masks growth_mask combined tail)
variable {n d m : ℕ} {c : ℝ} (hm : 8*(d+1)<m) (hc : 0<c) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (p : Model) (q : Bool) (F : ℝ → Weight n)
    (hs : ∀ h, 0<h → Scaled p q h (F h) G)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
include hm hc hg u hs in
lemma seven (g : ∀ b, controlled (Even.mask G j b) j d) :
    near (fun x : ℝ × ℝ => combined p q hl eq x.2 x.1 (Moment.path m c x.1) (F x.1) j / (x.1:ℂ)^(9/2:ℂ)) := by
  have e {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y : Bool) :=
    cells hm hc hg u j p q F hs
      (fun i b t => OpenEnd.edge (b:=t) p hl eq q y b (index p.m i) true)
      (fun _ _ => Shore.mixed p hl eq q y _ _)
      (fun _ _ => Moment.mixed p hl eq q y _ _) g
  have r := cells hm hc hg u j p q F hs
    (fun i b => residue3 p q b (index p.m i) k l)
    (fun i b => Shore.direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p)))
    (fun i b => Moment.direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p))) g
  simp only [Shore.combined,add_div,pairEnd,Finset.sum_div]
  exact r.add ((total (e (eq.symm ▸ hl) eq.symm)).add (total (e hl eq)))

variable {s t : Vec} (ss : 0<mag s) (st : 0<mag t) (hm₀ : 96<m)
include ss st hm₀ hc in
theorem regular_tag (z : Order.Tag) (hz : z ≠ .inl none) :
    near (fun x => Shore.tail p q hl eq s t (Moment.path m c x.1) z x) := by
  obtain ⟨P⟩ := available p
  let d := min (mag s) (mag t)
  let D := max (mag s) (mag t)
  have hd₀ : 0<d := lt_min ss st
  have hD : 0<D := ss.trans_le (le_max_left _ _)
  have b₁ : Band d D s := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D t := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees P d D
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) (i : Band d D s) (j : Band d D t) :=
    seven (d:=11) hm₀ hc (fun W => mix_reg W p s t ht (!q) y) (mixed_growth p ht hs (!q) y) 0
      p q (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t' (v 0) (v 1)) hl eq
      (fun r => ⟨_,b, fun _ => Even.double (!q) r P hd₀ hD i j y⟩)
  rcases z with (_|y)|⟨_|_,y⟩
  · exact False.elim (hz rfl)
  · exact seven (d:=8) (by omega) hc (fun W => direct_reg W p s t (!q) (some y)) (direct_growth p st ss (!q) (some y))
      0 p q (fun h => Split.direct p (Mean.up h s) (Mean.up h t) (!q) (some y))
      (fun _ hh a t' v => Mean.direct p hh ss st (!q) (some y) a t' (v 0)) hl eq
      (fun r => ⟨_,c, fun _ => Even.single (!q) r P hd₀ hD b₁ b₂ y⟩)
  · exact m ss st y b₁ b₂
  · exact m st ss y b₂ b₁

end MWZ.Cross
