module
public import MWZ.ShoreSigns
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! All seven earlier vertices with the singular later vertex, in the two branch orientations. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

def right (s t : Vec) (h : ℝ) := Even.bare p q (Mean.up h s) (Mean.up h t)
def across (V : Bool → Bool → ℝ → Wave) (a : Bool) (b c : ℝ) :=
  ∑ i : Bool, fibre p V i a b c

include ss st hd hd' in
lemma part_cell (V : Bool → Bool → ℝ → Wave) (hv : ∀ i a, Ready (V i a)) :
    Part (cell p 0 (right p q s t) δ V)
      (arc p q s t δ (fun b c => across p V true b c - across p V false b c)) := by
  have z := both (part_i p q ss st hd hd' V hv)
  apply z.replace (Shore.change 0 p q (right p q s t)
    (G:=Even.bare p q s t) (fun _ hh a z y => Mean.direct p hh ss st (!q) none a z (y 0)) V)
  filter_upwards with x
  filter_upwards with z
  simp only [arc,across,← Finset.mul_sum,← Finset.sum_div,Finset.sum_sub_distrib]

include ss st hd hd' hl eq in
theorem single :
    Part (tail p q hl eq s t δ (.inl none))
      (arc p q s t δ (fun b c => line p hl eq q true b c - line p hl eq q false b c)) := by
  have e {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y : Bool) :=
    part_cell p q ss st hd hd'
      (fun i b t => OpenEnd.edge (b:=t) p hl eq q y b (index p.m i) true)
      (fun _ _ => mixed p hl eq q y _ _)
  have r := part_cell p q ss st hd hd'
    (fun i b => residue3 p q b (index p.m i) k l)
    (fun i b => direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p)))
  apply (r.add ((both (e (eq.symm ▸ hl) eq.symm)).add (both (e hl eq)))).replace
  · filter_upwards with x
    change _ = combined p q hl eq x.2 x.1 δ (right p q s t x.1) 0 / _
    simp only [combined,add_div,pairEnd,Finset.sum_div]
    rfl
  filter_upwards with x
  filter_upwards with z
  simp only [arc,line,across,fibre,directLine,mixLine,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_sub_distrib]
  ring
end MWZ.Shore
