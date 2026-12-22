module
public import MWZ.PhaseRHS
/-! Every remaining Wick routing stays in a hard channel when only
12|34 collapses. Equal hard magnitudes are allowed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Link
variable {S : Set ℝ} {X : ℝ → Mom}
def exchanged : Pick → Bool
  | .a .. | .b .. | .c .. => true
  | _ => false

def Crossed (k : Mom) :=
  (∀ i : ℕ, i < 4 → 0 < mag (k i)) ∧
  (∀ i j : ℕ, i < 4 → j < 4 → i/2 ≠ j/2 → 0 < mag (k i + k j))

set_option maxHeartbeats 3000000 in
lemma places :
    ∀ i ∈ otherCollapsed, four i.d = true ∧ i.place.getD 1 1 < 4 ∧ i.place.getD 2 2 < 4 ∧
      i.place.getD 3 3 < 4 ∧ i.place.getD 0 0 < 4 ∧
      (exchanged i.d = true → i.place.getD 0 0 / 2 ≠ i.place.getD 1 1 / 2) := by
  decide +kernel

lemma regular {k : Mom} (h : Crossed k) : Window.Regular otherCollapsed k := by
  intro i hi
  obtain ⟨f,a,b,c,d,e⟩ := places i hi
  have t (x : exchanged i.d = true) : 0 < mag (i.reroute k 0 + i.reroute k 1) :=
    h.2 _ _ d a (e x)
  have A : 0 < mag (i.reroute k 1) := h.1 _ a
  have B : 0 < mag (i.reroute k 2) := h.1 _ b
  have C : 0 < mag (i.reroute k 3) := h.1 _ c
  cases u : i.d <;> rw [u] at f t
  · exact t rfl
  · exact ⟨t rfl,C⟩
  · refine ⟨t rfl,A,C,?_⟩
    intro g
    simp [g,four] at f
  · exact C
  · exact ⟨B,C⟩
  · contradiction
  · contradiction

lemma reroute (h : Frozen X S) (i : Item) : Frozen (fun t => i.reroute (X t)) S :=
  ⟨fun _ => h.cont _,fun _ => h.fixed _⟩

variable (w : Cutoffs) (p : Model)
theorem complement (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (c : IsCompact S) (h : Frozen X S) (v : ∀ t ∈ S, Crossed (X t)) :
    ContinuousOn (fun t => complementary w p (X t)) S := by
  have z : ContinuousOn (fun t => pureDyson w p p.BG (X t)) S := by
    apply (continuousOn_const (c:=pureDyson w p p.BG (X 0))).congr
    intro t ht
    have H : (fun n => Window.external (X t n) false) = (fun n => Window.external (X 0 n) false) := by
      funext n a u
      simp only [Window.external,h.fixed _ t ht]
    unfold pureDyson quarticFromAction
    dsimp only
    rw [H]
  obtain ⟨_,f,_,A,_,_,_⟩ := certificate p g pot hg
  have eq := ((Action.settles A.1 p.scale_pos p.principal A.2.1).2.2.2 A.2.2).1
  have a : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  apply z.add
  have d (L : List Item) (sub : L ⊆ otherCollapsed) :
      ContinuousOn (fun t => integrals L w p (X t)) S := by
    induction L with
    | nil => simp [integrals,continuousOn_const]
    | cons i L ih =>
      have hi := sub (List.mem_cons_self ..)
      exact (four_cont p w (reroute h i) c i.q i.d (places i hi).1
        (fun t ht => regular (v t ht) i hi)).add (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  apply (d _ (fun _ u => u)).congr
  intro t ht
  rw [← a]
  exact (assemble A otherCollapsed w _ (regular (v t ht))).2
end MWZ.Probe
