module
public import MWZ.Higher

/-! Derive the field contents of the tree sector directly from the
selected Wick words. External field labels below 5 are arbitrary momentum
groups. The two heavy charges carry labels 5 and 6. -/
@[expose] public section
namespace MWZ.Classification
open QFT.Wick

variable {n : ℕ} {w : Word ℕ n} {p : Partners w}

private lemma tally (f : Slot ℕ n → ℕ) (hp : p ∈ Higher.rule.select 0 w) :
    (w.map f).sum = ((lines w p).map fun i => f (w.get i) + f (w.get (p i))).sum := by
  obtain ⟨⟨hi,hf,_⟩,_⟩ := PairingRule.mem_select.mp hp
  have eq := ((lines_append_partners_perm hi hf).map (fun i => f (w.get i))).sum_eq
  have re : (List.finRange w.length).map w.get = w := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [List.map_append, List.sum_append, List.map_map] at eq
  rw [List.sum_map_add]
  conv_lhs => rw [← re,List.map_map]
  exact eq.symm

private def outside (i : Slot ℕ n) : ℕ := if i.site = none then 1 else 0

private lemma length_edges (hp : p ∈ Higher.rule.select 0 w) :
    (lines w p).length = (internal w p).length + (w.map outside).sum := by
  rw [tally _ hp]
  have ok := (PairingRule.mem_select.mp hp).1.2.2
  unfold internal
  induction lines w p with
  | nil => simp
  | cons i is ih =>
    have h := ok i
    cases hx : (w.get i).site <;> cases hy : (w.get (p i)).site <;>
      simp [-List.get_eq_getElem,PairingRule.allowed,hx,hy,outside] at h ih ⊢ <;> omega

private lemma per_vertex (e : List ℕ) (v : Fin n → List ℕ) (f : Slot ℕ n → ℕ) :
    ((word e v).map f).sum =
      (e.map fun x => f ⟨none,x⟩).sum +
      ((List.finRange n).map fun i => ((v i).map fun x => f ⟨some i,x⟩).sum).sum := by
  simp only [word,List.map_append,List.map_flatten,List.map_map,List.sum_append,
    List.flatMap_def,List.sum_flatten,Function.comp_def]

def mark (j x : ℕ) := if j = x then 1 else 0

def ports (j : ℕ) (xs : List ℕ) := (xs.map (mark j)).sum

private lemma per_charge {e : List ℕ} (v : Fin n → List ℕ) (he : ∀ x ∈ e, x < 5)
    {j : ℕ} (hj : 5 ≤ j) :
    ((word e v).map fun x => mark j x.field).sum =
      ((List.finRange n).map fun i => ports j (v i)).sum := by
  rw [per_vertex]
  have z : (e.map (mark j)).sum = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ite_eq_right (ne_of_gt (lt_of_lt_of_le (he x hx) hj))
  rw [z,zero_add]
  rfl

private lemma charge_conservation (hp : p ∈ Higher.rule.select 0 w) :
    (w.map fun x => mark 5 x.field).sum = (w.map fun x => mark 6 x.field).sum := by
  rw [tally _ hp,tally _ hp]
  congr 1
  apply List.map_congr_left
  intro i _
  have h := (PairingRule.mem_select.mp hp).1.2.2 i
  simp only [PairingRule.allowed,Bool.and_eq_true,Higher.rule] at h
  have e := h.2
  split at e
  · simp [-List.get_eq_getElem] at e
    simp [-List.get_eq_getElem,mark,e]
    split_ifs <;> omega
  · simp [-List.get_eq_getElem] at e
    rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [-List.get_eq_getElem,mark,a,b]

private lemma lengths (e : List ℕ) (v : Fin n → List ℕ)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    ((List.finRange n).map fun i => (v i).length).sum + 2 = e.length + 2*n := by
  have t := (PairingRule.mem_select.mp hp).2.1.2
  have h := two_mul_length_lines (PairingRule.mem_select.mp hp).1.1
    (PairingRule.mem_select.mp hp).1.2.1
  have e₁ := length_edges hp
  rw [per_vertex] at e₁
  simp [outside] at e₁
  have len : (word e v).length = e.length + ((List.finRange n).map fun i => (v i).length).sum := by
    simp [word,List.length_flatMap]
  omega

/-- Number of light legs, σ slots and σ† slots. -/
abbrev Profile := ℕ × ℕ × ℕ

def profile (xs : List ℕ) : Profile :=
  (xs.length - (ports 5 xs + ports 6 xs), ports 5 xs, ports 6 xs)
def profiles (v : Fin n → List ℕ) := (List.finRange n).map (profile ∘ v)

/-- The mixed Taylor support, allowing arbitrarily high light degree.
The heavy dependence of the original interaction is at most bilinear. -/
def mixed (x : Profile) : Prop :=
  0 < x.1 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1 ∧ 1 ≤ x.2.1+x.2.2

/-- Allow light contact vertices from the driven background as well. -/
def allowed (x : Profile) : Prop := 0 < x.1 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1

lemma mixed.allowed {x : Profile} (h : mixed x) : allowed x := ⟨h.1,h.2.1,h.2.2.1⟩

/-- Each missing heavy slot contributes a power of the source α. -/
def degree (x : Profile) := 2 - (x.2.1+x.2.2)

private lemma accounting (X : List Profile) (h : ∀ x ∈ X, allowed x) :
    (X.map degree).sum + (X.map fun x => x.2.1).sum +
      (X.map fun x => x.2.2).sum = 2 * X.length := by
  induction X with
  | nil => simp
  | cons x t ih =>
    have hx := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    unfold allowed at hx
    simp only [List.map_cons,List.sum_cons,List.length_cons,degree] at ih ⊢
    omega

private lemma total_legs (v : Fin n → List ℕ) (hv : ∀ i, allowed (profile (v i))) :
    ((List.finRange n).map fun i => (v i).length).sum =
    ((profiles v).map Prod.fst).sum +
    ((profiles v).map fun x => x.2.1).sum + ((profiles v).map fun x => x.2.2).sum := by
  rw [← List.sum_map_add, ← List.sum_map_add]
  unfold profiles
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  have hi := (hv i).1
  simp only [Function.comp_apply,profile] at hi ⊢
  omega

/-- Conservation of all legs in any α² Wick tree, before fixing its number
of vertices. The last equality exhausts the light slots on external legs. -/
theorem ports_of_tree (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, allowed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    ((profiles v).map fun x => x.2.1).sum + 1 = n ∧
    ((profiles v).map fun x => x.2.2).sum + 1 = n ∧
    ((profiles v).map Prod.fst).sum = e.length := by
  have H := accounting (profiles v) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hv i)
  have C : ((profiles v).map fun x => x.2.1).sum =
      ((profiles v).map fun x => x.2.2).sum := by
    have h := charge_conservation hp
    rw [per_charge v he (by decide),per_charge v he (by decide)] at h
    simpa only [profiles,List.map_map,Function.comp_def,profile] using h
  have hlen : (profiles v).length = n := by simp [profiles]
  have B := total_legs v hv
  have E := lengths e v hp
  omega

/-- A missing charge singles out an endpoint. -/
private lemma missing {X : List Profile} (f : Profile → ℕ)
    (h : (X.map f).sum < X.length) : ∃ x ∈ X, f x = 0 := by
  by_contra! bad
  have e := List.length_le_sum_of_one_le (X.map f) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact Nat.one_le_iff_ne_zero.mpr (bad x hx))
  rw [List.length_map] at e
  omega

private lemma saturated {α : Type} {X : List α} (f : α → ℕ)
    (h : (X.map f).sum = X.length) (hle : ∀ x ∈ X, f x ≤ 1) :
    ∀ x ∈ X, f x = 1 := by
  have z : (X.map fun x => 1-f x).sum = 0 := by
    have e : (X.map fun x => 1-f x+f x).sum = X.length := by
      have eq : X.map (fun x => 1-f x+f x) = X.map (fun _ => 1) := by
        apply List.map_congr_left
        intro x hx
        exact Nat.sub_add_cancel (hle x hx)
      simp [eq]
    rw [List.sum_map_add] at e
    omega
  intro x hx
  have e : 1-f x = 0 := List.sum_eq_zero_iff.mp z _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have := hle x hx
  omega

/-- Two opposite endpoints, followed by the multiset of neutral insertions. -/
def ends (a b : ℕ) (xs : List ℕ) : List Profile :=
  (a,1,0) :: (b,0,1) :: xs.map (fun i => (i,1,1))

private lemma orient (X : List Profile) (h : ∀ x ∈ X, mixed x)
    (hs : (X.map fun x => x.2.1).sum + 1 = X.length)
    (ht : (X.map fun x => x.2.2).sum + 1 = X.length) :
    ∃ a b xs, 0 < a ∧ 0 < b ∧ (∀ i ∈ xs, 0 < i) ∧ X.Perm (ends a b xs) := by
  obtain ⟨⟨a,s,t⟩,ha,ea⟩ := missing (X := X) (fun x => x.2.2) (by omega)
  have ax := h _ ha
  simp only [mixed] at ax
  change t = 0 at ea
  have bs : s = 1 := by omega
  subst t s
  have pa := List.perm_cons_erase ha
  let Y := X.erase (a,1,0)
  have hs' := (pa.map fun x => x.2.1).sum_eq
  have ht' := (pa.map fun x => x.2.2).sum_eq
  have len := pa.length_eq
  simp only [List.map_cons,List.sum_cons,List.length_cons] at hs' ht' len
  obtain ⟨⟨b,u,v⟩,hb,eb⟩ := missing (X := Y) (fun x => x.2.1) (by unfold Y; omega)
  have bx := h _ (List.mem_of_mem_erase hb)
  simp only [mixed] at bx
  change u = 0 at eb
  have bv : v = 1 := by omega
  subst u v
  let Z := Y.erase (b,0,1)
  have e : X.Perm ((a,1,0)::(b,0,1)::Z) :=
    pa.trans ((List.perm_cons_erase hb).cons _)
  have hz (x : Profile) (hx : x ∈ Z) : mixed x :=
    h _ (e.mem_iff.mpr (by simp [hx]))
  have es := (e.map fun x => x.2.1).sum_eq
  have et := (e.map fun x => x.2.2).sum_eq
  have ez := e.length_eq
  simp only [List.map_cons,List.sum_cons,List.length_cons] at es et ez
  have s₁ := saturated (X := Z) (fun x => x.2.1) (by omega) (fun x hx => (hz x hx).2.1)
  have t₁ := saturated (X := Z) (fun x => x.2.2) (by omega) (fun x hx => (hz x hx).2.2.1)
  refine ⟨a,b,Z.map Prod.fst,ax.1,bx.1,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (hz x hx).1
  · have eq : (Z.map Prod.fst).map (fun i => (i,1,1)) = Z := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id Z]
      apply List.map_congr_left
      intro x hx
      change (x.1,1,1) = x
      exact Prod.ext rfl (Prod.ext (s₁ x hx).symm (t₁ x hx).symm)
    rwa [ends,eq]

/-- Power counting at arbitrary multiplicity, with one endpoint of each
charge. Every remaining vertex contains a σ†σ pair. -/
theorem endpoints (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, mixed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    ∃ a b xs, 0 < a ∧ 0 < b ∧ (∀ i ∈ xs, 0 < i) ∧
      (profiles v).Perm (ends a b xs) ∧ a+b+xs.sum=e.length := by
  obtain ⟨s,t,eq⟩ := ports_of_tree e v he (fun i => (hv i).allowed) hα hp
  have hlen : (profiles v).length = n := by simp [profiles]
  obtain ⟨a,b,xs,ha,hb,hx,perm⟩ := orient (profiles v) (by
    intro x hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact hv i) (s.trans hlen.symm) (t.trans hlen.symm)
  have g := (perm.map Prod.fst).sum_eq
  simp [ends,Function.comp_def] at g
  exact ⟨a,b,xs,ha,hb,hx,perm,by omega⟩

/-- Exchange the two charges globally. -/
def reverse (v : Profile) : Profile := (v.1,v.2.2,v.2.1)

def SameClass (xs ys : List Profile) := xs.Perm ys ∨ xs.Perm (ys.map reverse)

private lemma match_ends {X : List Profile} {a b : ℕ} {xs : List ℕ}
    (p : X.Perm (ends a b xs)) :
    SameClass X (ends a b xs) ∧ SameClass X (ends b a xs) := by
  refine ⟨.inl p,.inr (p.trans ?_)⟩
  simp only [ends,List.map_cons,List.map_map,Function.comp_def,reverse]
  exact List.Perm.swap _ _ _

/-- The two-site words in the same label convention as Higher. -/
def label : Field → ℕ
  | .L => 1 | .R => 4 | .S => 5 | .T => 6

def pair (d : Route) (i : Fin 2) : List ℕ := (slots d i).map label

theorem four (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hn : e.length = 4) (hv : ∀ i, mixed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    SameClass (profiles v) (profiles (pair .collapsed)) ∨
    SameClass (profiles v) (profiles Higher.b) ∨
    SameClass (profiles v) (profiles Higher.c) ∨
    SameClass (profiles v) (profiles (pair .single)) ∨
    SameClass (profiles v) (profiles Higher.e) := by
  obtain ⟨a,b,xs,ha,hb,hx,h,s⟩ := endpoints e v he hv hα hp
  have eqB : (profiles Higher.b).Perm (ends 2 1 [1]) := by decide +kernel
  have eqC : (profiles Higher.c).Perm (ends 1 1 [1,1]) := by decide +kernel
  have eqE : (profiles Higher.e).Perm (ends 1 1 [2]) := by decide +kernel
  have len := List.length_le_sum_of_one_le xs hx
  match xs with
  | [] =>
    simp only [List.sum_nil] at s
    have cases : (a=2 ∧ b=2) ∨ (a=3 ∧ b=1) ∨ (a=1 ∧ b=3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (match_ends h).1
    · exact .inr (.inr (.inr (.inl (match_ends h).1)))
    · exact .inr (.inr (.inr (.inl (match_ends h).2)))
  | [x] =>
    have hx' := hx x (by simp)
    simp only [List.sum_cons,List.sum_nil] at s
    have cases : (a=2 ∧ b=1 ∧ x=1) ∨ (a=1 ∧ b=2 ∧ x=1) ∨ (a=1 ∧ b=1 ∧ x=2) := by omega
    rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .inr (.inl (.inl (h.trans eqB.symm)))
    · exact .inr (.inl (.inr (h.trans (by decide +kernel))))
    · exact .inr (.inr (.inr (.inr (.inl (h.trans eqE.symm)))))
  | x :: y :: xs =>
    have hx' := hx x (by simp)
    have hy' := hx y (by simp)
    simp only [List.sum_cons,List.length_cons] at len s
    have ea : a=1 := by omega
    have eb : b=1 := by omega
    have ex : x=1 := by omega
    have ey : y=1 := by omega
    have es : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst a b x y xs
    exact .inr (.inr (.inl (.inl (h.trans eqC.symm))))

theorem three (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hn : e.length = 3) (hv : ∀ i, mixed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    SameClass (profiles v) (profiles (pair .squeezed)) ∨
    SameClass (profiles v) (profiles Higher.bis) := by
  obtain ⟨a,b,xs,ha,hb,hx,h,s⟩ := endpoints e v he hv hα hp
  have len := List.length_le_sum_of_one_le xs hx
  match xs with
  | [] =>
    simp only [List.sum_nil] at s
    have cases : (a=2 ∧ b=1) ∨ (a=1 ∧ b=2) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (match_ends h).1
    · exact .inl (match_ends h).2
  | x :: xs =>
    have hx' := hx x (by simp)
    simp only [List.sum_cons,List.length_cons] at len s
    have ea : a=1 := by omega
    have eb : b=1 := by omega
    have ex : x=1 := by omega
    have es : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst a b x xs
    exact .inr (.inl (h.trans (by decide +kernel)))

private lemma external_light {e : List ℕ} {v : Fin n → List ℕ}
    (he : ∀ x ∈ e, x < 5) (i : Fin (word e v).length)
    (hi : ((word e v).get i).site = none) : ((word e v).get i).field < 5 := by
  generalize hk : (word e v).get i = x at *
  have hx := List.get_mem (word e v) i
  rw [hk] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact he j hj
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    contradiction

private def token (x : Slot ℕ n) : ℕ := outside x + mark 5 x.field

private lemma disjoint (hp : p ∈ Higher.rule.select 0 w)
    (he : ∀ i : Fin w.length, (w.get i).site = none → (w.get i).field < 5)
    (i : Fin w.length) : token (w.get i) + token (w.get (p i)) ≤ 1 := by
  have h := (PairingRule.mem_select.mp hp).1.2.2 i
  simp only [PairingRule.allowed,Higher.rule,Bool.false_and,Bool.or_false,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have a := he i
  have b := he (p i)
  obtain ⟨hne,h⟩ := h
  unfold token outside mark
  split at h
  · rw [beq_iff_eq] at h
    split_ifs <;> first | omega | grind
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> split_ifs <;> grind

/-- Every individual internal edge connects the two heavy charges.
This conclusion applies to each term, even before summing over graphs. -/
theorem heavy_edges (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, allowed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v))
    {i j : Fin n} {x y : ℕ} (h : Edge.bulk i j x y ∈ graph (word e v) p) :
    (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) := by
  have charge := (ports_of_tree _ _ he hv hα hp).1
  have count : (((word e v).map fun x => mark 5 x.field).sum) + 1 = n := by
    rw [per_charge v he (by decide)]
    simpa only [profiles,List.map_map,Function.comp_def,profile] using charge
  have sat := saturated (X := lines (word e v) p) (fun k =>
    token ((word e v).get k) + token ((word e v).get (p k))) (by
      rw [← tally token hp]
      have hlen := length_edges hp
      have tree := (PairingRule.mem_select.mp hp).2.1.2
      unfold token
      rw [List.sum_map_add]
      omega) (fun k _ => disjoint hp (external_light he) k)
  obtain ⟨k,hk,hk'⟩ := List.mem_filterMap.mp h
  have t := sat k hk
  have a := (PairingRule.mem_select.mp hp).1.2.2 k
  simp only [PairingRule.allowed,Higher.rule,Bool.and_eq_true] at a
  cases h₁ : ((word e v).get k).site <;>
    cases h₂ : ((word e v).get (p k)).site <;>
    simp [-List.get_eq_getElem,h₁,h₂,Edge.bulk,Edge.boundary] at hk'
  obtain ⟨_,_,rfl,rfl⟩ := hk'
  have b := a.2
  split at b
  · rw [beq_iff_eq] at b
    simp only [token,outside,h₁,h₂,reduceCtorEq,ite_false,mark] at t
    split_ifs at t <;> omega
  · simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using b

/-! ## Generating the words from the interaction density -/

/-- A choice of the heavy fields in the mixed Taylor series. -/
inductive Charge | pos | neg | pair

def labels : Charge → List ℕ
  | .pos => [5]
  | .neg => [6]
  | .pair => [6,5]

/-- Arbitrary external momentum labels can be assigned to the light
fields in each term. n means n + 1 light fields. -/
structure Term where
  n : ℕ
  charge : Charge
  momenta : Fin (n+1) → Fin 5

def Term.word (t : Term) :=
  (List.ofFn fun i => (t.momenta i).val) ++ labels t.charge

def charges (n : ℕ) : Charge → Profile
  | .pos => (n+1,1,0)
  | .neg => (n+1,0,1)
  | .pair => (n+1,1,1)

theorem term_profile (t : Term) : profile t.word = charges t.n t.charge := by
  have h (j : ℕ) (hj : 5 ≤ j) :
      ((List.ofFn fun i => (t.momenta i).val).map (mark j)).sum = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact ite_eq_right (ne_of_gt ((t.momenta i).isLt.trans_le hj))
  simp only [profile,Term.word,ports,List.map_append,List.sum_append,List.length_append,
    List.length_ofFn,h 5 le_rfl,h 6 (by decide)]
  cases t.charge <;> simp [charges,labels,mark]

theorem term_mixed (t : Term) : mixed (profile t.word) := by
  rw [term_profile]
  cases t.charge <;> simp [charges,mixed]

noncomputable section
open Complex

/-- Local data in (2.4), with z,w the two phases and B,C the driven
background values. X, U and Q denote ξ, ξ̇ and (∂ξ)². -/
structure Data where
  c : ℂ
  α : ℂ
  Λ : ℂ
  l : ℂ
  z : ℂ
  w : ℂ
  B : ℂ
  C : ℂ
  X : ℂ
  U : ℂ
  Q : ℂ

namespace Data
variable (d : Data)

/-- Project to terms containing both species with independent variables
x for light fluctuations, S and T for the heavy charges, and ρ scaling
α and its driven background. -/
def density (ρ x S T : ℂ) :=
  let f := Action.perturbed d.c (ρ*d.α) d.Λ d.l d.z d.w (ρ*d.B) (ρ*d.C)
    d.X d.U d.Q S T
  f x 1 - f x 0 - f 0 1 + f 0 0

def neutral (i : ℕ) :=
  (if i = 0 then -2*(1-d.c)*d.l*d.U else 0) + (if i = 1 then (1-d.c)*d.Q else 0)

def coeff (i : ℕ) : Charge → ℂ
  | .pos => d.z*(d.C*d.neutral i + d.α*(-I*d.X)^(i+1)/(i+1).factorial)
  | .neg => d.w*(d.B*d.neutral i + d.α*(I*d.X)^(i+1)/(i+1).factorial)
  | .pair => d.neutral i

def term (ρ x S T : ℂ) (i : ℕ) (c : Charge) :=
  let j := charges i c
  (x/d.Λ)^j.1 * ρ^(degree j) * S^j.2.1 * T^j.2.2 * d.coeff i c

private theorem series (y z : ℂ) :
    HasSum (fun i : ℕ => y^(i+1)*(z^(i+1)/(i+1).factorial)) (exp (y*z)-1) := by
  have h : HasSum (fun i : ℕ => (y*z)^(i+1)/(i+1).factorial) (exp (y*z)-1) := by
    rw [hasSum_nat_add_iff (f := fun i : ℕ => (y*z)^i/i.factorial) 1]
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (y*z)
  exact h.congr_fun fun i => by rw [mul_pow,mul_div_assoc]

private lemma neutral_sum (y : ℂ) :
    HasSum (fun i => y^(i+1) * d.neutral i)
      (y*(-2*(1-d.c)*d.l*d.U)+y^2*((1-d.c)*d.Q)) := by
  apply ((hasSum_ite_eq 0 (y*(-2*(1-d.c)*d.l*d.U))).add
    (hasSum_ite_eq 1 (y^2*((1-d.c)*d.Q)))).congr_fun
  intro i
  unfold neutral
  split_ifs <;> simp_all

private lemma project (ρ x S T : ℂ) (hΛ : d.Λ ≠ 0) :
    d.density ρ x S T =
    let y := x/d.Λ
    (ρ*S*d.z*d.C + ρ*T*d.w*d.B + S*T) *
        (y*(-2*(1-d.c)*d.l*d.U)+y^2*((1-d.c)*d.Q)) +
    ρ*S*d.z*d.α*(exp (y*(-I*d.X))-1) + ρ*T*d.w*d.α*(exp (y*(I*d.X))-1) := by
  simp only [density, Action.perturbed,Action.interaction,zero_mul,exp_zero,one_mul,
    mul_zero,add_zero]
  rw [show x*(-I*d.X/d.Λ) = x/d.Λ*(-I*d.X) by ring,
      show x*(I*d.X/d.Λ) = x/d.Λ*(I*d.X) by ring]
  field_simp
  ring

/-- Exact convergent expansion of the mixed action, including every
order of the exponential. The exponents of ρ and 1/Λ are read off from
the same profile that labels the Wick classification. -/
theorem expansion (ρ x S T : ℂ) (hΛ : d.Λ ≠ 0) :
    HasSum (fun i => d.term ρ x S T i .pos + d.term ρ x S T i .neg +
      d.term ρ x S T i .pair) (d.density ρ x S T) := by
  rw [project d ρ x S T hΛ]
  apply ((((d.neutral_sum (x/d.Λ)).mul_left (ρ*S*d.z*d.C + ρ*T*d.w*d.B + S*T)).add
    ((series (x/d.Λ) (-I*d.X)).mul_left (ρ*S*d.z*d.α))).add
    ((series (x/d.Λ) (I*d.X)).mul_left (ρ*T*d.w*d.α))).congr_fun
  intro i
  simp [term,charges,degree,coeff]
  ring
end Data
end
/-- The net coupling power for an arbitrary collection of Taylor terms
taken from the expansion above. -/
theorem power_count (e : List ℕ) (V : Fin n → Term) (he : ∀ x ∈ e, x < 5)
    (hα : ((profiles (Term.word ∘ V)).map degree).sum = 2)
    {p : Partners (word e (Term.word ∘ V))}
    (hp : p ∈ Higher.rule.select 0 (word e (Term.word ∘ V))) (ρ Λ : ℂ) :
    (∏ i, (1/Λ)^((charges (V i).n (V i).charge).1) *
      ρ^(degree (charges (V i).n (V i).charge))) = ρ^2/Λ^e.length := by
  have h := (ports_of_tree e _ he (fun i => (term_mixed (V i)).allowed) hα hp).2.2
  simp only [profiles,List.map_ofFn,Function.comp_def,term_profile,
    ← List.ofFn_eq_map,List.sum_ofFn] at h hα
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    h,hα,div_pow,one_pow,mul_comm,← div_eq_mul_one_div]

/-- Assemble support, graph enumeration and power counting without a
separate hypothesis on which vertices or diagram classes were retained. -/
theorem classify (e : List ℕ) (V : Fin n → Term) (he : ∀ x ∈ e, x < 5)
    (hα : ((profiles (Term.word ∘ V)).map degree).sum = 2)
    {p : Partners (word e (Term.word ∘ V))}
    (hp : p ∈ Higher.rule.select 0 (word e (Term.word ∘ V))) :
    let X := profiles (Term.word ∘ V)
    (∀ {i j x y}, Edge.bulk i j x y ∈ graph (word e (Term.word ∘ V)) p →
      (x=5 ∧ y=6) ∨ (x=6 ∧ y=5)) ∧
    (e.length = 3 → SameClass X (profiles (pair .squeezed)) ∨
      SameClass X (profiles Higher.bis)) ∧
    (e.length = 4 → SameClass X (profiles (pair .collapsed)) ∨
      SameClass X (profiles Higher.b) ∨ SameClass X (profiles Higher.c) ∨
      SameClass X (profiles (pair .single)) ∨ SameClass X (profiles Higher.e)) := by
  have h : ∀ i, mixed (profile ((Term.word ∘ V) i)) := fun i => term_mixed (V i)
  exact ⟨fun {_ _ _ _} => heavy_edges _ _ he (fun i => (h i).allowed) hα hp, fun a => three _ _ he a h hα hp,
    fun a => four _ _ he a h hα hp⟩

/-- Heavy ports on a specified side of a cut. -/
def onSide (side : Fin n → Bool) (x : Slot ℕ n) : ℕ :=
  match x.site with
  | none => 0
  | some i => if side i then mark 5 x.field + mark 6 x.field else 0

/-- A line crosses the heavy cut exactly when one of its two heavy slots
is on this side. Light lines contribute zero. -/
def crossings (side : Fin n → Bool) (w : Word ℕ n) (p : Partners w) : ℕ :=
  ((lines w p).map fun i =>
    (onSide side (w.get i) + onSide side (w.get (p i))) % 2).sum

def chosen (side : Fin n → Bool) (v : Fin n → List ℕ) :=
  ((List.finRange n).filter side).map (profile ∘ v)

private lemma parity {α : Type} (X : List α) (f : α → ℕ) :
    (X.map f).sum % 2 = (X.map fun x => f x % 2).sum % 2 := by
  induction X with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; omega

def heavy (x : Profile) := x.2.1 + x.2.2

theorem cut_parity (e : List ℕ) (v : Fin n → List ℕ)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v))
    (side : Fin n → Bool) :
    ((chosen side v).map heavy).sum % 2 = crossings side (word e v) p % 2 := by
  have H := tally (onSide side) hp
  rw [per_vertex] at H
  have E (l : List (Fin n)) :
      (((l.filter side).map (profile ∘ v)).map heavy).sum =
      (l.map fun i => ((v i).map fun x => onSide side ⟨some i,x⟩).sum).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases h : side i <;>
        simp only [List.filter_cons,h,ite_true,Bool.false_eq_true,ite_false,
          List.map_cons,List.sum_cons,ih] <;>
        simp [onSide,h,profile,ports,heavy,List.sum_map_add]
  rw [chosen,E]
  have z : (e.map fun x => onSide side ⟨none,x⟩).sum = 0 := by simp [onSide]
  rw [z,zero_add] at H
  rw [H,parity]
  rfl

private def supports (Y : List Profile) (k : ℕ) : Bool :=
  Y.sublists.any fun s => decide ((s.map Prod.fst).sum = k ∧ (s.map heavy).sum % 2 = 1)

private lemma support {X A B : List Profile} {k : ℕ} (h : X.Subperm A)
    (g : SameClass A B) (hk : (X.map Prod.fst).sum = k) (hodd : (X.map heavy).sum % 2 = 1) :
    supports B k = true ∨ supports (B.map reverse) k = true := by
  have mono (Y) (p : X.Subperm Y) : supports Y k = true := by
    obtain ⟨xs,hperm,hx⟩ := p
    apply List.any_eq_true.mpr
    refine ⟨xs,List.mem_sublists.mpr hx,decide_eq_true ?_⟩
    rw [(hperm.map Prod.fst).sum_eq,(hperm.map heavy).sum_eq]
    exact ⟨hk,hodd⟩
  exact g.imp (fun p => mono _ (h.trans p.subperm)) (fun p => mono _ (h.trans p.subperm))

/-- If a single heavy line separates the indicated external multiplicity,
only (a,b,c) can contribute to a two-versus-two cut, and only (b,c,d,e)
to a one-versus-three cut. -/
theorem channels (e : List ℕ) (V : Fin n → Term) (he : ∀ x ∈ e, x < 5)
    (hα : ((profiles (Term.word ∘ V)).map degree).sum = 2)
    {p : Partners (word e (Term.word ∘ V))}
    (hp : p ∈ Higher.rule.select 0 (word e (Term.word ∘ V))) (hn : e.length = 4)
    (side : Fin n → Bool) (hcut : crossings side (word e (Term.word ∘ V)) p = 1) :
    let X := profiles (Term.word ∘ V)
    let k := ((chosen side (Term.word ∘ V)).map Prod.fst).sum
    (k = 2 → SameClass X (profiles (pair .collapsed)) ∨
      SameClass X (profiles Higher.b) ∨ SameClass X (profiles Higher.c)) ∧
    (k = 1 → SameClass X (profiles Higher.b) ∨ SameClass X (profiles Higher.c) ∨
      SameClass X (profiles (pair .single)) ∨ SameClass X (profiles Higher.e)) := by
  have classes := (classify e V he hα hp).2.2 hn
  have hsub : (chosen side (Term.word ∘ V)).Subperm (profiles (Term.word ∘ V)) :=
    (List.filter_sublist.map _).subperm
  have hodd := cut_parity _ _ hp side
  rw [hcut] at hodd
  constructor
  · intro hk
    rcases classes with a|b|c|d|f
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
    · exact absurd (support hsub d hk hodd) (by decide +kernel)
    · exact absurd (support hsub f hk hodd) (by decide +kernel)
  · intro hk
    rcases classes with a|b
    · exact absurd (support hsub a hk hodd) (by decide +kernel)
    · exact b

private lemma slot_mem {e : List ℕ} {v : Fin n → List ℕ}
    {i : Fin (word e v).length} {j : Fin n} (hi : ((word e v).get i).site = some j) :
    ((word e v).get i).field ∈ v j := by
  generalize hk : (word e v).get i = x at *
  have hx := List.get_mem (word e v) i
  rw [hk] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    contradiction
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hv,rfl⟩ := List.mem_map.mp ha
    simp at hi
    exact hi ▸ hv

private lemma port_of_mem {x : ℕ} {l : List ℕ} (h : x ∈ l) : 1 ≤ ports x l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [ports,mark]
    · exact le_trans (ih h) (Nat.le_add_left _ _)

/-- A pure ξ insertion arising from the driven background would be an isolated
contact. Every connected exchange at this order uses only mixed vertices. -/
theorem exchange_mixed (e : List ℕ) (v : Fin n → List ℕ) (hn : 1 < n)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, allowed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) (j : Fin n) :
    mixed (profile (v j)) := by
  refine ⟨(hv j).1,(hv j).2.1,(hv j).2.2,?_⟩
  obtain ⟨⟨a,b⟩,ha,hb⟩ := (connected_iff _).mp (PairingRule.mem_select.mp hp).2.2 [j]
    (List.singleton_sublist.mpr (List.mem_finRange _)) (by simp) (by simp; omega)
  obtain ⟨k,hk,hsite⟩ := List.mem_filterMap.mp ha
  cases h₁ : ((word e v).get k).site <;>
    cases h₂ : ((word e v).get (p k)).site <;>
    simp [-List.get_eq_getElem,h₁,h₂] at hsite
  obtain ⟨rfl,rfl⟩ := hsite
  rename_i a b
  have h := heavy_edges e v he hv hα hp (i:=a) (j:=b)
      (x:=((word e v).get k).field) (y:=((word e v).get (p k)).field)
      (List.mem_filterMap.mpr ⟨k,hk,by simp [-List.get_eq_getElem,h₁,h₂]⟩)
  have ha := slot_mem h₁
  have hb' := slot_mem h₂
  have H : 5 ∈ v j ∨ 6 ∈ v j := by
    simp only [List.mem_singleton] at hb
    by_cases h' : a = j <;> by_cases h'' : b = j <;> simp [h',h''] at hb <;> grind
  rcases H with h | h
  · exact (port_of_mem h).trans (Nat.le_add_right _ _)
  · exact (port_of_mem h).trans (Nat.le_add_left _ _)

namespace Data
open Complex
noncomputable section

/-- Terms with at least one light perturbation, without projecting onto
heavy exchange. The constant background and heavy-only free terms cancel. -/
def allLight (d : Data) (ρ x S T : ℂ) :=
  let f := Action.perturbed d.c (ρ*d.α) d.Λ d.l d.z d.w (ρ*d.B) (ρ*d.C)
    d.X d.U d.Q S T
  f x 1 - f 0 1

def contact (d : Data) (i : ℕ) :=
  d.z*d.w*(d.B*d.C*d.neutral i +
    d.α*(d.B*((-I*d.X)^(i+1)/(i+1).factorial)+d.C*((I*d.X)^(i+1)/(i+1).factorial)))

/-- All additional Taylor terms are pure ξ contacts with source degree two.
Together with `exchange_mixed` this justifies dropping them for exchange. -/
theorem full_expansion (d : Data) (ρ x S T : ℂ) (hΛ : d.Λ ≠ 0) :
    HasSum (fun i => d.term ρ x S T i .pos + d.term ρ x S T i .neg +
      d.term ρ x S T i .pair + (x/d.Λ)^(i+1) * ρ^2 * d.contact i) (d.allLight ρ x S T) := by
  let y := x/d.Λ
  have h := (d.expansion ρ x S T hΛ).add
    ((((d.neutral_sum y).mul_left (ρ^2*d.z*d.w*d.B*d.C)).add
     ((series y (-I*d.X)).mul_left (ρ^2*d.z*d.w*d.α*d.B))).add
     ((series y (I*d.X)).mul_left (ρ^2*d.z*d.w*d.α*d.C)))
  convert h using 1
  · funext i
    unfold contact y
    ring
  · simp only [allLight,density,Action.perturbed,Action.interaction,zero_mul,mul_zero,
      exp_zero,one_mul,add_zero]
    rw [show x*(-I*d.X/d.Λ) = y*(-I*d.X) by unfold y; ring,
        show x*(I*d.X/d.Λ) = y*(I*d.X) by unfold y; ring]
    unfold y
    field_simp
    ring
end
end Data

/-- Every tree generated by these interaction terms has even source order
at least two. This argument precedes the restriction to leading order. -/
theorem leading_order (e : List ℕ) (v : Fin n → List ℕ)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, allowed (profile (v i)))
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    ∃ k : ℕ, ((profiles v).map degree).sum = 2 + 2*k := by
  have H := accounting (profiles v) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hv i)
  have C : ((profiles v).map fun x => x.2.1).sum =
      ((profiles v).map fun x => x.2.2).sum := by
    have h := charge_conservation hp
    rw [per_charge v he (by decide),per_charge v he (by decide)] at h
    simpa only [profiles,List.map_map,Function.comp_def,profile] using h
  have count : ((word e v).map fun x => mark 5 x.field).sum =
      ((profiles v).map fun x => x.2.1).sum := by
    rw [per_charge v he (by decide)]
    simp only [profiles,List.map_map,Function.comp_def,profile]
  have bound : ((word e v).map token).sum ≤ (lines (word e v) p).length := by
    rw [tally _ hp]
    generalize lines (word e v) p = L
    induction L with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have d := disjoint hp (external_light he) i
      omega
  have hlen : (profiles v).length = n := by simp [profiles]
  have hedges := length_edges hp
  have tree := (PairingRule.mem_select.mp hp).2.1.2
  unfold token at bound
  rw [List.sum_map_add] at bound
  exact ⟨n-1-((profiles v).map fun x => x.2.1).sum, by omega⟩

/-- Exchange classification without a mixed-sector projection: connectivity
removes the pure light contacts at leading source order. -/
theorem exchanges (e : List ℕ) (v : Fin n → List ℕ) (hn : 1 < n)
    (he : ∀ x ∈ e, x < 5) (hv : ∀ i, allowed (profile (v i)))
    (hα : ((profiles v).map degree).sum = 2)
    {p : Partners (word e v)} (hp : p ∈ Higher.rule.select 0 (word e v)) :
    let X := profiles v
    (e.length = 3 → SameClass X (profiles (pair .squeezed)) ∨
      SameClass X (profiles Higher.bis)) ∧
    (e.length = 4 → SameClass X (profiles (pair .collapsed)) ∨
      SameClass X (profiles Higher.b) ∨ SameClass X (profiles Higher.c) ∨
      SameClass X (profiles (pair .single)) ∨ SameClass X (profiles Higher.e)) := by
  have m := exchange_mixed e v hn he hv hα hp
  exact ⟨fun a => three _ _ he a m hα hp,fun a => four _ _ he a m hα hp⟩

end MWZ.Classification
