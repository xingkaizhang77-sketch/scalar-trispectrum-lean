module
public import MWZ.GeneralPath

/-! The selected 12|34 channel at a conserved quartet. Even if other
diagonals also vanish, membership is determined by the external labels
on the two sides of a cut. The same link and the same orientation work
throughout the path. -/
open Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Spectrum MWZ.Selection

/-- The momentum in the actual Dyson input comes with a fixed sign
determined by which side of the line was used for routing. -/
def PairLine (X : ℝ → Mom) (i : Item) (r : ℕ) : Prop :=
  ∃ Q : ℝ → Vec,
    (∀ s, (i.job (X s)).s.internal r = some (Q s)) ∧
    ((∀ᶠ s in pos0, Q s = X s 0 + X s 1) ∨
     (∀ᶠ s in pos0, Q s = -(X s 0 + X s 1))) ∧
    (∀ᶠ s in pos0, mag (Q s) = s) ∧
    Tendsto (fun s => mag (Q s)) pos0 (𝓝 0)

/-- The conditions apply separately to each represented Wick graph.
The middle equivalence excludes the specified split, not other soft lines. -/
structure PairSelection (X : ℝ → Mom) : Prop where
  wick : ∀ i ∈ Link.ledger, ∀ u, i ∈ collapsed ↔
    fromWick Selection.pair (i.job 0).L (i.job 0).side (i.job 0).both i.place u
  cuts : ∀ i ∈ Link.ledger, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    (i ∈ collapsed ↔ cut Selection.pair i.place G) ∧
    (i ∈ rest Selection.pair Link.ledger ↔ ¬cut Selection.pair i.place G) ∧
    (i ∈ collapsed ↔ ∃ a r x y, G.filter (passes a) = [.link r x y] ∧
      (labels i.place a G).Perm Selection.pair ∧ PairLine X i r)
  routes : ∀ i ∈ Link.ledger, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    ∀ a r x y, G.filter (passes a) = [.link r x y] →
      (labels i.place a G).Perm Selection.pair → PairLine X i r

variable {k l : ℝ} {X : ℝ → Mom}

private lemma route_pair (h : Path k l X) (i : Item) (m : i ∈ Link.ledger)
    (G) (g : G ∈ (i.job 0).L.target) (u : useGraph (i.job 0).both G = true)
    (a r x y) (e : G.filter (passes a) = [.link r x y])
    (t : (labels i.place a G).Perm Selection.pair) : PairLine X i r := by
  have b : Bond.link r x y ∈ G := (List.mem_filter.mp
    (show Bond.link r x y ∈ G.filter (passes a) by rw [e]; simp)).1
  let Q := fun s => vector (labels i.place ((i.job 0).side r) G) (X s)
  have v (s : ℝ) : vector (labels i.place a G) (X s) = X s 0 + X s 1 := by
    exact (t.map (X s)).sum_eq.trans (by simp [Selection.pair])
  have orient : (∀ᶠ s in pos0, Q s = X s 0 + X s 1) ∨
      (∀ᶠ s in pos0, Q s = -(X s 0 + X s 1)) := by
    rcases only i _ g a _ b e with direct|opposite
    · exact .inl (.of_forall fun s => by rw [direct] at v; exact v s)
    right
    filter_upwards [h.physical] with s hs
    have z := (pair_consistent i m _ g u).2
    have c : vector (labels i.place (fun _ => true) G) (X s) = 0 := by
      exact (z.map (X s)).sum_eq.trans (by
        rw [show List.range 4 = [0,1,2,3] by decide]
        simpa [← add_assoc] using hs.1)
    have p := cut_flip G ((i.job 0).side r) (assign i.place (X s))
      ((labels_momentum i.place (X s) _ _).trans c)
    rw [labels_momentum,labels_momentum] at p
    rw [opposite] at v
    exact neg_eq_iff_eq_neg.mp (p.symm.trans (v s))
  have size : ∀ᶠ s in pos0, mag (Q s) = s := by
    rcases orient with d|d <;>
      filter_upwards [d,h.physical] with s a t <;> rw [a] <;> first | exact t.2 | exact (mag_flip _).trans t.2
  exact ⟨Q,fun s => (wire i (X s) _ g u r x y b).2,orient,size,
    (show Tendsto (fun s : ℝ => s) pos0 (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr' (size.mono fun _ c => c.symm)⟩

theorem Path.pair_selection (h : Path k l X) : PairSelection X := by
  have ab := Selection.prove.ab
  refine ⟨?_,?_,route_pair h⟩
  · intro i m u
    rw [← ab.comparison]
    exact ab.wick i m u
  intro i m G g u
  have c := ab.allCuts i m G g u
  have d : i ∈ collapsed ↔ cut Selection.pair i.place G := by
    rw [← ab.comparison]; exact c
  refine ⟨d,?_,d.trans ⟨?_,?_⟩⟩
  · rw [← c]
    simp [rest,selected,m]
  · rintro ⟨a,r,x,y,e,t⟩
    exact ⟨a,r,x,y,e,t,route_pair h i m G g u a r x y e t⟩
  · rintro ⟨a,r,x,y,e,t,_⟩
    exact ⟨a,r,x,y,e,t⟩

theorem Path.readout (h : Path k l X) (hk : 0<k) (hl : 0<l)
    {p : Model} {g : Action.Grad} {pot f v : Wave} (heom : EOM p g pot f v) :
    PairSelection X ∧ ∀ᶠ s in pos0, ∀ w, GeneralDyson.Readout w p (f 0) (X s) s := by
  obtain ⟨d,D,hd,_,cfg⟩ := h.band hk hl
  refine ⟨h.pair_selection,?_⟩
  filter_upwards [cfg,h.physical,self_mem_nhdsWithin] with s conf hs pos
  exact fun w => GeneralDyson.read w heom hd conf pos hs.2

end MWZ.General
