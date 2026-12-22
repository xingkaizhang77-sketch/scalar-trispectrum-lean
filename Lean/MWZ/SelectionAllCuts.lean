module
public import MWZ.SelectionSoft

/-! Recover the same decisions without consulting *any* chosen side
function: quantify over every bipartition of the internal vertices. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
variable {n : ℕ}

def bondID : Bond n → ℕ
  | .leg .. => 0
  | .link r _ _ => r

def onlySides (L : Layout n) (s : Sides n) :=
  ∀ G ∈ L.target, ∀ a : Fin n → Bool, ∀ e ∈ G, G.filter (passes a) = [e] →
    (a = s (bondID e) ∨ a = opp (s (bondID e)))

instance (L : Layout n) (s : Sides n) : Decidable (onlySides L s) := by
  unfold onlySides; infer_instance

theorem allA : onlySides A cutA := by decide +kernel
theorem allB : onlySides B cutB := by decide +kernel
theorem allC : onlySides C cutC := by decide +kernel
theorem allD : onlySides D cutD := by decide +kernel
theorem allE : onlySides E cutE := by decide +kernel
theorem allT : onlySides T cutD := by decide +kernel
theorem allU : onlySides U cutE := by decide +kernel

theorem only (i : Item) : onlySides (i.job 0).L (i.job 0).side := by
  rcases i with ⟨p,q,d⟩
  cases d with
  | a => exact allA
  | b => exact allB
  | c => exact allC
  | d => exact allD
  | e => exact allE
  | t => exact allT
  | u => exact allU

/-- No channel numbers or side tables are used on the right. -/
def cut (I p : Labels) (G : List (Bond n)) :=
  ∃ a : Fin n → Bool, ∃ r v w,
    G.filter (passes a) = [.link r v w] ∧ (labels p a G).Perm I

def Intrinsic (I : Labels) (S : List Item) :=
  ∀ i ∈ S, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    (i ∈ selected I S ↔ cut I i.place G)

lemma flip_passes (a : Fin n → Bool) : passes (opp a) = passes a := by
  funext e
  cases e with
  | leg => rfl
  | link r v w => cases h : a v <;> cases u : a w <;> simp [passes,opp,h,u]

theorem intrinsic {I : Labels} {S : List Item} (v : Exact n I S) : Intrinsic I S := by
  intro i m G g u
  rw [(v i m 0 G g u).1]
  constructor
  · rintro ⟨r,x,y,l,t⟩
    have e := (wire i 0 _ g u _ _ _ l).1
    rcases t with t|t
    · exact ⟨_,_,_,_,e,t⟩
    · exact ⟨_,r,x,y,by rw [flip_passes]; exact e,t⟩
  · rintro ⟨a,r,x,y,e,t⟩
    have l : Bond.link r x y ∈ G := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes a) by rw [e]; simp)).1
    refine ⟨r,x,y,l,?_⟩
    rcases only i _ g a _ l e with rfl|rfl
    · exact Or.inl t
    · exact Or.inr t

/-- With one soft external label, every rejected path has, at each
internal cut, a side containing exactly one hard external label. -/
def rigid (n : ℕ) (I : Labels) (i : Item) :=
  test I i = false → ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    ∀ e ∈ G, passes ((i.job 0).side (bondID e)) e = true →
    ∃ h : Fin (n-1), touches [h.val] i.place ((i.job 0).side (bondID e)) G ∨
      touches [h.val,n-1] i.place ((i.job 0).side (bondID e)) G

instance (n : ℕ) (I : Labels) (i : Item) : Decidable (rigid n I i) := by
  unfold rigid; infer_instance

theorem rigid4 : ∀ i ∈ Link.full, rigid 4 fourth i := by decide +kernel
theorem rigid3 : ∀ i ∈ threeLedger, rigid 3 third i := by decide +kernel

/-- No testing a mode function at momentum zero. Compare the vector
carried by the wire at the limiting external assignment itself. -/
def Vanishes (k : Mom) (i : Item) (G : List (Bond (i.job 0).n)) :=
  ∃ r x y, Bond.link r x y ∈ G ∧ (i.job k).s.internal r = some 0

def SingleSoft (n : ℕ) (S : List Item) :=
  ∀ i ∈ S, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    ∀ k : Mom, vector (List.range n) k = 0 → k (n-1) = 0 →
      (∀ h : Fin (n-1), k h ≠ 0) → (i ∈ selected [n-1] S ↔ Vanishes k i G)

theorem external {n : ℕ} {S : List Item}
    (v : ∀ i ∈ S, consistent n [n-1] i 0)
    (h : ∀ i ∈ S, rigid n [n-1] i) : SingleSoft n S := by
  intro i m G g u k hc hz hh
  obtain ⟨e,t⟩ := v i m G g u
  have hc' := (t.map k).sum_eq.trans hc
  rw [selected,List.mem_filter,and_iff_right m]
  constructor
  · intro yes
    obtain ⟨r,x,y,l,a⟩ := (hits_iff ..).mp (e.trans yes)
    refine ⟨r,x,y,l,?_⟩
    rw [(wire i k _ g u r x y l).2]
    rcases flips a k hc' with z|z <;> rw [z] <;> simp [vector,hz]
  · rintro ⟨r,x,y,l,b⟩
    by_contra! no
    simp at no
    obtain ⟨d,a⟩ := wire i k _ g u r x y l
    rw [a,Option.some.injEq] at b
    have hit := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes ((i.job 0).side r)) by rw [d]; simp)).2
    obtain ⟨j,z⟩ := h i m no G g u _ l hit
    apply hh j
    rcases z with z|z <;> rcases flips z k hc' with z|z <;>
      simp only [bondID,vector,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hz,
        add_zero] at z <;> rw [vector,z] at b <;> simpa using b


open Filter
open scoped Topology

def SoftWire (K : ℝ → Mom) (i : Item) (G : List (Bond (i.job 0).n)) :=
  ∃ r x y, Bond.link r x y ∈ G ∧
    ∃ Q : ℝ → Vec, (∀ s, (i.job (K s)).s.internal r = some (Q s)) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 0)

def ExternalPath (n : ℕ) (S : List Item) :=
  ∀ i ∈ S, ∀ G ∈ (i.job 0).L.target, useGraph (i.job 0).both G = true →
    ∀ (K : ℝ → Mom) (k : Mom), (∀ j, Tendsto (fun s => K s j) (𝓝[>] 0) (𝓝 (k j))) →
      vector (List.range n) k = 0 → k (n-1) = 0 → (∀ h : Fin (n-1), k h ≠ 0) →
      (i ∈ selected [n-1] S ↔ SoftWire K i G)

theorem external_path {n : ℕ} {S : List Item} (h : SingleSoft n S) :
    ExternalPath n S := by
  intro i m G g u K k lim hk hz hh
  have C (p : Labels) : Tendsto (fun s => vector p (K s)) (𝓝[>] 0) (𝓝 (vector p k)) := by
    induction p with
    | nil => exact tendsto_const_nhds
    | cons a l ih =>
      simp only [vector,List.map_cons,List.sum_cons] at *
      exact (lim a).add ih
  rw [h i m G g u k hk hz hh]
  constructor
  · rintro ⟨r,x,y,l,e⟩
    rw [(wire i k G g u r x y l).2,Option.some.injEq] at e
    refine ⟨r,x,y,l,fun s => vector (labels i.place ((i.job 0).side r) G) (K s),
      fun s => (wire i (K s) G g u r x y l).2,?_⟩
    exact e ▸ C (labels i.place ((i.job 0).side r) G)
  · rintro ⟨r,x,y,l,Q,e,b⟩
    refine ⟨r,x,y,l,?_⟩
    have z : (fun s => vector (labels i.place ((i.job 0).side r) G) (K s)) = Q := by
      funext s
      exact Option.some.inj (((wire i (K s) G g u r x y l).2).symm.trans (e s))
    have v := C (labels i.place ((i.job 0).side r) G)
    rw [z] at v
    rw [(wire i k G g u r x y l).2,tendsto_nhds_unique v b]

end MWZ.Selection
