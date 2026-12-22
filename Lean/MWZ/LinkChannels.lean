module
public import MWZ.LinkLate
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
/-- At the level of the vertex counts: h and u count internal heavy
and light lines. P counts pure light vertices from the driven source.
m, d and t have one heavy leg and respectively 1, 2, 3 light legs.
c and g have two heavy legs and respectively 1 and 2 light legs.
For a connected diagram a pure light vertex would have to use a
light line unless it is the only vertex. -/
theorem tree_counts (P m d t c g h u ext : ℕ)
    (power : 2*P + m + d + t = 2)
    (bulk : 2*h = m + d + t + 2*(c+g))
    (tree : h + u + 1 = P + m + d + t + c + g)
    (conn : P > 0 → u > 0 ∨ P + m + d + t + c + g = 1)
    (legs : ext + m + 2*d + 3*t + c + 2*g = 4 + 2*u)
    (pure : P = 0 → ext = 0) :
    u = 0 ∧
    ((P = 1 ∧ ext = 4 ∧ m+d+t+c+g = 0) ∨
     (P = 0 ∧ ((d = 2 ∧ m+t+c+g = 0) ∨
      (m = 1 ∧ d = 1 ∧ c = 1 ∧ t+g = 0) ∨
      (m = 2 ∧ c = 2 ∧ d+t+g = 0) ∨
      (t = 1 ∧ m = 1 ∧ d+c+g = 0) ∨
      (m = 2 ∧ g = 1 ∧ d+t+c = 0)))) := by
  have hu : u = 0 := by omega
  refine ⟨hu,?_⟩
  by_cases hp : P = 0
  · refine Or.inr ⟨hp,?_⟩
    have he := pure hp
    by_cases hd : d = 2
    · exact Or.inl ⟨hd,by omega⟩
    right
    by_cases ht : t = 1
    · exact Or.inr (Or.inr (Or.inl ⟨ht,by omega,by omega⟩))
    by_cases h1 : d = 1
    · exact Or.inl ⟨by omega,h1,by omega,by omega⟩
    right
    by_cases hg : g = 1
    · exact Or.inr (Or.inr ⟨by omega,hg,by omega⟩)
    exact Or.inl ⟨by omega,by omega,by omega⟩
  exact Or.inl ⟨by omega,by omega,by omega⟩

/-- The two §6.2 channel lists are slices of the same sum. The
complement depends on which of the two lists was selected. -/
def restAB : Places := [[0,2,1,3],[0,3,1,2]]
def restBB : Places := [[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0]]
def restCB : Places := [[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,2,3,0],[1,3,2,0],[2,0,3,1],[2,1,3,0]]
def restBS : Places := [[0,1,3,2],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,3,0,1],[2,3,1,0]]
def restCS : Places := [[0,1,3,2],[1,0,3,2],[2,0,3,1]]
def restDS : Places := [[0,1,3,2],[0,2,3,1],[1,2,3,0]]
def restES : Places := [[0,3,1,2],[1,3,0,2],[2,3,0,1]]

def otherCollapsed :=
  Window.attach restAB picksA ++ Window.attach restBB picksB ++ Window.attach restCB picksC ++
  Window.attach blocksD picksD ++ Window.attach blocksE picksE
def otherSingle :=
  Window.attach blocksA picksA ++ Window.attach restBS picksB ++ Window.attach restCS (choicesC true) ++
  Window.attach restDS picksD ++ Window.attach restES picksE

variable (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom)
lemma orderPlus (a b : List Item) : orders (a++b) w M B k = orders a w M B k + orders b w M B k := by
  simp [orders]
lemma splitBlock (x a b : Places) (u : List Pick) (e : x.Perm (a++b)) :
    orders (Window.attach x u) w M B k =
      orders (Window.attach a u) w M B k + orders (Window.attach b u) w M B k := by
  rw [← orderPlus]
  have d : (Window.attach x u).Perm (Window.attach a u ++ Window.attach b u) := by
    unfold Window.attach
    rw [← List.flatMap_append]
    exact e.flatMap_right _
  exact (d.map (fun i => i.d.start w M B (i.reroute k) i.q)).sum_eq

theorem collapsed_part : orders ledger w M B k =
    orders Window.collapsed w M B k + orders otherCollapsed w M B k := by
  simp only [ledger,collapsed,otherCollapsed,orderPlus]
  rw [splitBlock w M B k blocksA plain restAB picksA (by decide +kernel),
    splitBlock w M B k blocksB pairB restBB picksB (by decide +kernel),
    splitBlock w M B k blocksC pairC restCB picksC (by decide +kernel)]
  change _ = orders (Window.attach plain picksA) w M B k + orders (Window.attach pairB picksB) w M B k + orders (Window.attach pairC picksC) w M B k + _
  ac_rfl

theorem single_part : orders full w M B k =
    orders Window.single w M B k + orders otherSingle w M B k := by
  simp only [full,single,otherSingle,orderPlus]
  rw [splitBlock w M B k blocksB singleBE restBS picksB (by decide +kernel),
    splitBlock w M B k fullC singleC restCS (choicesC true) (by decide +kernel),
    splitBlock w M B k blocksD plain restDS picksD (by decide +kernel),
    splitBlock w M B k blocksE singleBE restES picksE (by decide +kernel)]
  change _ = orders (Window.attach singleBE picksB) w M B k + orders (Window.attach singleC (choicesC true)) w M B k + orders (Window.attach plain picksD) w M B k + orders (Window.attach singleBE picksE) w M B k + _
  ac_rfl
end MWZ.Link
