module
public import MWZ.LinkCertificate

/-!
An external channel is a set of boundary labels, up to taking the other
side of a one-edge cut. No diagram names, small numerical thresholds or
preselected lists occur in the test. A path is represented by its bonds.
The tag-to-side map is the one checked by Window.Matched on each internal
bond. Thus the very same cut also routes the propagator used by Dyson.
-/
open Clock Clock.Bulk Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window
variable {n : ℕ}

abbrev Labels := List ℕ
abbrev Sides (n : ℕ) := ℕ → Fin n → Bool

def labels (p : Labels) (a : Fin n → Bool) (G : List (Bond n)) : Labels :=
  G.filterMap (fun e => match e with
    | .leg i v => if a v then some (p.getD i i) else none
    | .link .. => none)

def opp (a : Fin n → Bool) := fun v => !(a v)

def touches (I p : Labels) (a : Fin n → Bool) (G : List (Bond n)) :=
  (labels p a G).Perm I ∨ (labels p (opp a) G).Perm I

instance (I p : Labels) (a : Fin n → Bool) (G : List (Bond n)) :
    Decidable (touches I p a G) := by unfold touches; infer_instance

/-- Test all actual links. Boundary legs cannot trigger the test. -/
def hits (I p : Labels) (s : Sides n) (G : List (Bond n)) : Bool :=
  G.any fun e => match e with
    | .leg .. => false
    | .link r _ _ => decide (touches I p (s r) G)

theorem hits_iff (I p : Labels) (s : Sides n) (G : List (Bond n)) :
    hits I p s G = true ↔
      ∃ r i j, Bond.link r i j ∈ G ∧ touches I p (s r) G := by
  rw [hits,List.any_eq_true]
  constructor
  · rintro ⟨e,m,b⟩
    cases e with
    | leg => contradiction
    | link r i j => exact ⟨r,i,j,m,of_decide_eq_true b⟩
  · rintro ⟨r,i,j,m,b⟩
    exact ⟨.link r i j,m,decide_eq_true b⟩

theorem labels_perm (p : Labels) (a : Fin n → Bool) {G H : List (Bond n)}
    (h : G.Perm H) : (labels p a G).Perm (labels p a H) :=
  h.filterMap _

theorem hits_perm (I p : Labels) (s : Sides n) {G H : List (Bond n)}
    (h : G.Perm H) : hits I p s G = hits I p s H := by
  apply Bool.eq_iff_iff.mpr
  rw [hits_iff,hits_iff]
  apply exists_congr; intro r
  apply exists_congr; intro i
  apply exists_congr; intro j
  refine and_congr h.mem_iff (or_congr ?_ ?_)
  · exact ⟨(labels_perm p (s r) h).symm.trans, (labels_perm p (s r) h).trans⟩
  · exact ⟨(labels_perm p (opp (s r)) h).symm.trans, (labels_perm p (opp (s r)) h).trans⟩

/-- Reordering the bonds does not change a contraction's eligibility. -/
def predicate (I p : Labels) (s : Sides n) (both : Bool) :
    Multiset (Bond n) → Bool :=
  Quot.lift (fun G => useGraph both G && hits I p s G)
    (by
      intro G H h
      have x : G.Perm H := h
      have e : useGraph both G = useGraph both H := by
        unfold useGraph; rw [x.any_eq]
      rw [e,hits_perm I p s x])

/-- Raw bosonic Wick contractions, retaining multiplicity, with arbitrary
vertex permutation. Selection is carried through the multiset equality. -/
def wick (L : Layout n) (u : Equiv.Perm (Fin n)) :=
  (↑((contractions L u).map (record u)) : Multiset (Multiset (Bond n)))

theorem wick_eq {L : Layout n} (h : L.Valid) (u : Equiv.Perm (Fin n)) :
    wick L u = L.expected := by
  rw [wick,h,ite_eq_left (fun _ _ e => u.injective e)]

theorem wick_cut {L : Layout n} (h : L.Valid) (u : Equiv.Perm (Fin n))
    (I p : Labels) (s : Sides n) (both : Bool) :
    (wick L u).map (predicate I p s both) =
      ↑(L.target.map fun G => useGraph both G && hits I p s G) := by
  rw [wick_eq h u,Layout.expected,Multiset.map_coe,List.map_map]
  rfl

def vector (I : Labels) (k : Mom) := (I.map k).sum
def assign (p : Labels) (k : Mom) : Mom := fun j => k (p.getD j j)

lemma labels_momentum (p : Labels) (k : Mom) (a : Fin n → Bool) (G : List (Bond n)) :
    cutSum a (assign p k) G = vector (labels p a G) k := by
  induction G with
  | nil => simp [cutSum,vector,labels]
  | cons e G ih =>
    unfold cutSum vector labels at *
    cases e with
    | leg i v => cases h : a v <;> simp [h,assign] at * <;> exact ih
    | link => simp [ih]

def carries (S : Spec n) (r : ℕ) (Q : Vec) :=
  S.internal r = some Q ∨ S.internal r = some (-Q)

/-- The sign only reflects which side is used to route the line. -/
theorem momentum {q both : Bool} {L : Layout n} {S : Spec n} {s : Sides n}
    (h : Matched q both L S s) {I p : Labels} {G : List (Bond n)}
    {k : Mom} (hp : S.k = assign p k)
    (hG : G ∈ L.target) (hu : useGraph both G)
    (hc : cutSum (fun _ => true) S.k G = 0) (hh : hits I p s G) :
    ∃ r i j, G.filter (passes (s r)) = [.link r i j] ∧ carries S r (vector I k) := by
  obtain ⟨r,i,j,m,t⟩ := (hits_iff ..).mp hh
  obtain ⟨one,e⟩ := h.wires G hG hu _ m
  refine ⟨r,i,j,one,?_⟩
  have eq (a : Fin n → Bool) (b : (labels p a G).Perm I) :
      cutSum a S.k G = vector I k := by
    rw [hp,labels_momentum]
    exact (b.map k).sum_eq
  rcases t with t|t
  · exact Or.inl (e.trans (congrArg some (eq _ t)))
  · have y := (cut_flip G (s r) S.k hc).symm.trans (eq _ t)
    exact Or.inr (e.trans (congrArg some (neg_eq_iff_eq_neg.mp y)))

/-- Along any conserving external momentum path, the routed magnitude
on the selected cut has the prescribed soft limit. -/
theorem soft {α : Type} {l : Filter α} {I : Labels} {K : α → Mom} {Q : α → Vec}
    (directed : ∀ᶠ x in l, Q x = vector I (K x) ∨ Q x = -vector I (K x))
    (h : Tendsto (fun x => mag (vector I (K x))) l (𝓝 0)) :
    Tendsto (fun x => mag (Q x)) l (𝓝 0) := by
  apply h.congr'
  filter_upwards [directed] with x hx
  rcases hx with e|e
  · rw [e]
  · simp [e,mag,scalar]

end MWZ.Selection
