module
public import MWZ.SelectionLedger

/-! A fixed link, not a different existential witness at each
momentum, becomes soft on the specified momentum path. -/
open Clock Clock.Bulk Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window

theorem wire (i : Item) (k : Mom) :
    ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
      ∀ r a b, Bond.link r a b ∈ G →
        G.filter (passes ((i.job 0).side r)) = [.link r a b] ∧
        (i.job k).s.internal r = some (vector (labels i.place ((i.job 0).side r) G) k) := by
  have h (G) (g : G ∈ (i.job k).L.target) (u : useGraph (i.job k).both G)
      (r a b) (m : Bond.link r a b ∈ G) :
      G.filter (passes ((i.job k).side r)) = [.link r a b] ∧
      (i.job k).s.internal r = some (vector (labels i.place ((i.job k).side r) G) k) := by
    have z := (matched i k).wires _ g u _ m
    rw [wired,assigned,labels_momentum] at z
    exact z
  rcases i with ⟨p,q,d⟩; cases d <;> exact h

lemma flips {n : ℕ} {I p : Labels} {s : Fin n → Bool} {G : List (Bond n)}
    (h : touches I p s G) (k : Mom) (hc : vector (labels p (fun _ => true) G) k = 0) :
    vector (labels p s G) k = vector I k ∨ vector (labels p s G) k = -vector I k := by
  rcases h with h|h
  · exact Or.inl (h.map k).sum_eq
  · have u := cut_flip G s (assign p k) ((labels_momentum p k _ _).trans hc)
    rw [labels_momentum,labels_momentum] at u
    exact Or.inr (neg_eq_iff_eq_neg.mp (u.symm.trans (h.map k).sum_eq))

def Path (n : ℕ) (I : Labels) (S : List Item) : Prop :=
  ∀ i ∈ selected I S, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    ∃ r a b, G.filter (passes ((i.job 0).side r)) = [.link r a b] ∧
      ∃ Q : Mom → Vec, (∀ k, (i.job k).s.internal r = some (Q k)) ∧
      ∀ K : ℝ → Mom, (∀ᶠ x in 𝓝[>] (0 : ℝ), vector (List.range n) (K x) = 0) →
        Tendsto (fun x => mag (vector I (K x))) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun x => mag (Q (K x))) (𝓝[>] 0) (𝓝 0)

theorem along {n : ℕ} {I : Labels} {S : List Item}
    (v : ∀ i ∈ S, consistent n I i 0) : Path n I S := by
  intro i m G g u
  obtain ⟨h,b⟩ := List.mem_filter.mp m
  obtain ⟨e,t⟩ := v i h G g u
  obtain ⟨r,a,d,f,l⟩ := (hits_iff ..).mp (e.trans b)
  refine ⟨r,a,d,(wire i 0 G g u _ _ _ f).1,vector (labels i.place ((i.job 0).side r) G),
    fun k => (wire i k G g u _ _ _ f).2,fun K hh ht => soft ?_ ht⟩
  filter_upwards [hh] with x hx
  exact flips l _ ((t.map (K x)).sum_eq.trans hx)

/-- Single-vertex contact graphs have no internal line. -/
theorem contact {L : Layout 1} {s : Spec 1} {f : Sides 1} {q b : Bool}
    (h : Matched q b L s f) (I p : Labels) (G : List (Bond 1))
    (g : G ∈ L.target) (u : useGraph b G) : hits I p f G = false := by
  by_contra! e; simp at e
  obtain ⟨r,x,y,m,_⟩ := (hits_iff ..).mp e
  have z := h.wires G g u _ m
  rw [wired] at z
  have ne := (List.mem_filter.mp (show Bond.link r x y ∈ G.filter (passes (f r))
    by rw [z.1]; exact List.mem_singleton_self _)).2
  rw [passes,Subsingleton.elim x y] at ne
  simp at ne

end MWZ.Selection
