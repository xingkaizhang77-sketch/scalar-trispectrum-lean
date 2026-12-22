module
public import MWZ.LinkChannels
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
/-- Expand each representative under the label symmetries of its
unoriented layout. In A swap within pairs and exchange the two ends.
In D permute the triple. B has a single interchangeable pair. C and E
have two groups of two when the crossed path is kept inside C. -/
def order2 (i j : ℕ) : Places := [[i,j],[j,i]]
def permPair (r : List ℕ) : Places :=
  (order2 (r.getD 0 0) (r.getD 1 1)).flatMap fun a =>
    (order2 (r.getD 2 2) (r.getD 3 3)).map fun b => a ++ b
def labelsA (r : List ℕ) : Places :=
  permPair r ++ permPair [r.getD 2 2,r.getD 3 3,r.getD 0 0,r.getD 1 1]
def labelsB (r : List ℕ) : Places :=
  (order2 (r.getD 0 0) (r.getD 1 1)).map fun a => a ++ [r.getD 2 2,r.getD 3 3]
def labelsC (r : List ℕ) : Places :=
  (order2 (r.getD 0 0) (r.getD 2 2)).flatMap fun a =>
    (order2 (r.getD 1 1) (r.getD 3 3)).map fun b =>
      [a.getD 0 0,b.getD 0 1,a.getD 1 2,b.getD 1 3]
def labelsD (r : List ℕ) : Places :=
  (r.take 3).permutations'.map fun u => u ++ [r.getD 3 3]

def Complete (blocks : Places) (orbit : List ℕ → Places) :=
  (blocks.flatMap orbit).Perm (List.range 4).permutations' ∧ (blocks.flatMap orbit).Nodup

theorem all_labels : Complete blocksA labelsA ∧ Complete blocksB labelsB ∧
    Complete fullC labelsC ∧ Complete blocksD labelsD ∧ Complete blocksE permPair := by
  unfold Complete
  decide +kernel

/-- A pure contact integral plus the literal §6.2 channel and its
complement, all evaluated on the same finite time window. -/
def completed (w : Cutoffs) (M : Model) (X : Late.Legs) (selection rest : List Item) :=
  (∫ t, overall M X.p X.q X.r X.s * tr (pureV (physical M X w.ha) X) t ∂window w) +
   (integrals selection w M (mom X.p X.q X.r X.s) + integrals rest w M (mom X.p X.q X.r X.s))

def Channel (w : Cutoffs) (M : Model) (B : ℂ) (X : Late.Legs) (selection rest : List Item) :=
  Result selection w M B (mom X.p X.q X.r X.s) ∧
  Result rest w M B (mom X.p X.q X.r X.s) ∧
  dyson4 w M B X = completed w M X selection rest

variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
theorem channel (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs)
    (s r : List Item) (hs : ∀ i ∈ s, validPlace i.place) (hr : ∀ i ∈ r, validPlace i.place)
    (e : orders full w M (f 0) (mom X.p X.q X.r X.s) =
      orders s w M (f 0) (mom X.p X.q X.r X.s) + orders r w M (f 0) (mom X.p X.q X.r X.s)) :
    Channel w M (f 0) X s r := by
  have a := assemble h s w _ (fun i hi => permitted _ (routes X) i (hs i hi))
  have b := assemble h r w _ (fun i hi => permitted _ (routes X) i (hr i hi))
  refine ⟨a,b,?_⟩
  rw [dyson4,e,fromQuartic,(pure_has h w X).2,a.2,b.2,completed]

set_option maxHeartbeats 4500000 in
theorem goodLists :
    (∀ i ∈ Window.collapsed, validPlace i.place) ∧
    (∀ i ∈ Window.single, validPlace i.place) ∧
    (∀ i ∈ otherCollapsed, validPlace i.place) ∧
    (∀ i ∈ otherSingle, validPlace i.place) ∧
    otherCollapsed.length = 308 ∧ otherSingle.length = 246 := by
  decide +kernel

theorem both_channels (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    Channel w M (f 0) X Window.collapsed otherCollapsed ∧
    Channel w M (f 0) X Window.single otherSingle := by
  obtain ⟨hc,hs,hr,ht,_,_⟩ := goodLists
  exact ⟨channel h w X _ _ hc hr ((two_ledgers h w X).trans (collapsed_part w M (f 0) _)),
    channel h w X _ _ hs ht (single_part w M (f 0) _)⟩

/-- End-to-end certificate for the prescribed rotated four-light-leg
tree sector. Both lines in the finite-window part use the old §6.2
lists themselves. No limit of an incomplete list is required. -/
theorem certificate (M : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    (Complete blocksA labelsA ∧ Complete blocksB labelsB ∧ Complete fullC labelsC ∧
      Complete blocksD labelsD ∧ Complete blocksE permPair) ∧
    ∃ f v : Wave, EOM M g pot f v ∧
      (∀ η, Action.VertexExpansion M.α M.Λ M.M2 M.c M.l (metric η) f) ∧
      Reconstructs M (f 0) ∧
      ∀ X : Late.Legs,
      (∀ w : Cutoffs, w.a ≤ w.b →
        Channel w M (f 0) X Window.collapsed otherCollapsed ∧
        Channel w M (f 0) X Window.single otherSingle ∧
        Result full w M (f 0) (mom X.p X.q X.r X.s) ∧
        dyson4 w M (f 0) X = treeBD M X w.ha w.b) ∧
      ∀ {a : ℝ} (ha : a < 0),
        (closedNumerator (physical M X ha) X.p X.q X.r X.s =O[future] fun t => t^4) ∧
        Tendsto (cutoffSum M (f 0) X ha) future (𝓝 (treeBD M X ha 0)) := by
  obtain ⟨f,v,h,hm,hv,hx⟩ := from_action_to_limit M g pot hg
  refine ⟨all_labels,f,v,h,hm,hv,fun X => ⟨fun w hw => ?_,fun ha => ?_⟩⟩
  · obtain ⟨a,b⟩ := both_channels h w X
    obtain ⟨d,e,r⟩ := (hx X).1 w hw
    exact ⟨a,b,d,e.trans r⟩
  · exact ⟨(sum_before_limit _ _ _ _ _).1,(hx X).2 ha⟩
end MWZ.Link
