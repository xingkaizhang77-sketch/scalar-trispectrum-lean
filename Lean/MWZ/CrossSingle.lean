module
public import MWZ.CrossArc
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
open MWZ.Shore (Ready grouped cell masks growth_mask arc fibre power_phase masks_add signed across)
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

include ss st in
lemma part_cell (V : Bool → Bool → ℝ → Wave) (hv : ∀ i a, Ready (V i a))
    (g : ∀ i a, Moment.decay (V i a)) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
    Part (fun x => cell p 0 (Shore.right p q s t) (Moment.path m c x.1) V x)
      (fun x => arc p q s t (Moment.path m c x.1)
        (fun b c => across p V true b c - across p V false b c) x) := by
  filter_upwards [eventually_all.mpr (part_i p q ss st V hv g)] with m r c hc
  have z := both (fun i => r i c hc)
  apply z.replace (change 0 p q (Shore.right p q s t)
    (G:=Even.bare p q s t) (fun _ hh a z y => Mean.direct p hh ss st (!q) none a z (y 0)) V)
  filter_upwards with x
  filter_upwards with z
  simp only [arc,across,← Finset.mul_sum,← Finset.sum_div,Finset.sum_sub_distrib]

include ss st hl eq in
theorem single :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
    Part (fun x => Shore.tail p q hl eq s t (Moment.path m c x.1) (.inl none) x)
      (fun x => arc p q s t (Moment.path m c x.1)
        (fun b c => Shore.line p hl eq q true b c - Shore.line p hl eq q false b c) x) := by
  have e {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y : Bool) :=
    part_cell p q ss st
      (fun i b t => OpenEnd.edge (b:=t) p hl eq q y b (index p.m i) true)
      (fun _ _ => Shore.mixed p hl eq q y _ _)
      (fun _ _ => Moment.mixed p hl eq q y _ _)
  have r := part_cell p q ss st
    (fun i b => residue3 p q b (index p.m i) k l)
    (fun i b => Shore.direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p)))
    (fun i b => Moment.direct p hl eq q b _ (Moving.ne p (Flux.index_sq i p)))
  filter_upwards [r,eventually_all.mpr (e (eq.symm ▸ hl) eq.symm),eventually_all.mpr (e hl eq)]
    with m v a b c hc
  apply ((v c hc).add ((both (fun i => a i c hc)).add (both (fun i => b i c hc)))).replace
  · filter_upwards with x
    change _ = Shore.combined p q hl eq x.2 x.1 (Moment.path m c x.1) (Shore.right p q s t x.1) 0 / _
    simp only [Shore.combined,add_div,pairEnd,Finset.sum_div]
    rfl
  filter_upwards with x
  filter_upwards with z
  simp only [arc,Shore.line,across,fibre,Shore.directLine,Shore.mixLine,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_sub_distrib]
  ring

end MWZ.Cross
