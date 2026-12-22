module
public import MWZ.WindowCross
public import MWZ.AttachShape
public import MWZ.SelectionProof

/-! Relabel the complete single-soft integral at fixed SK window. -/
open Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window

variable (p : Model) (w : Cutoffs) (K : Mom)

private theorem swap_full (hk : Conserved K) (q x y : Bool) :
    sk (window w) (rhsC p K q x y true) =
      sk (window w) (rhsC p (swapMom K) q x y true) := by
  have hp : Conserved (swapMom K) := by
    change K 2 + K 1 + K 0 + K 3 = 0
    unfold Conserved at hk
    rw [← hk]
    abel
  have h (a : Signs 4) (t : Times 4) :
      rhsC p K q x y true a t =
      rhsC p (swapMom K) q x y true (a ∘ swapSites) (t ∘ swapSites) := by
    rw [crossed_pointwise p K hk, crossed_pointwise p (swapMom K) hp]
    have e : swapMom (swapMom K) = K := by funext n; simp [swapMom]
    have f : (a ∘ swapSites) ∘ swapSites = a := by funext n; simp [swapSites]
    have g : (t ∘ swapSites) ∘ swapSites = t := by funext n; simp [swapSites]
    rw [e,f,g,add_comm]
  rw [← swap_sk w (rhsC p (swapMom K) q x y true),funext (fun a => funext (h a))]

private def slotK (L : List ℕ) (K : Mom) : Mom := fun n => K (L.getD n n)
private def be : List ℕ := [0,2,1,3]
private def l : List ℕ := [1,2,0,3]
private def r : List ℕ := [2,0,1,3]
private def c : List ℕ := [1,0,2,3]
private def i : List ℕ := [0,1,2,3]

private theorem symm (x y : Vec) : scalar x y = scalar y x :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem swap_b (q : Bool) (x : Option Bool) (y : Bool) :
    rhsB p (slotK be K) q x y = rhsB p (slotK r K) q x y := by
  funext a t
  have a0 : ins p (.charged q x (K 0) (K 2)) (a 0) (t 0) =
      ins p (.charged q x (K 2) (K 0)) (a 0) (t 0) := by
    cases x <;> simp [ins,factor,fac,symm (K 0) (K 2)]
  simp only [rhsB,slotK,r,be,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,a0]
  rw [add_comm (K 0) (K 2)]
  ac_rfl

private theorem swap_e (q s x y : Bool) :
    rhsE p (slotK be K) q s x y = rhsE p (slotK r K) q s x y := by
  funext a t
  have a0 : ins p (.neutral s (K 0) (K 2)) (a 0) (t 0) =
      ins p (.neutral s (K 2) (K 0)) (a 0) (t 0) := by
    simp [ins,factor,fac,symm (K 0) (K 2)]
  simp only [rhsE,slotK,r,be,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,a0]
  ac_rfl

private theorem cyc_d (q y : Bool) :
    rhsD p (slotK i K) q y = rhsD p (slotK r K) q y := by
  funext a t
  simp only [rhsD,slotK,r,i,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  ac_rfl

private theorem switch_c (k : Conserved K) (q x y : Bool) :
    sk (window w) (rhsC p (slotK be K) q x y true) =
      sk (window w) (rhsC p (slotK l K) q x y true) ∧
    sk (window w) (rhsC p (slotK c K) q x y true) =
      sk (window w) (rhsC p (slotK r K) q x y true) := by
  unfold Conserved at k
  constructor
  · rw [swap_full p w _ _ q x y]
    · rfl
    change K 0 + K 2 + K 1 + K 3 = 0
    rw [← k]
    abel
  · rw [swap_full p w _ _ q x y]
    · rfl
    change K 1 + K 0 + K 2 + K 3 = 0
    rw [← k]
    abel

private def part (places : List ℕ) (ds : List Pick) :=
  integrals (attach [places] ds) w p K

private theorem part_eq (a b : List ℕ) (ds : List Pick)
    (h : ∀ q, ∀ d ∈ ds, d.finish w p (slotK a K) q = d.finish w p (slotK b K) q) :
    part p w K a ds = part p w K b ds := by
  unfold part integrals
  apply congrArg List.sum
  simp only [attach,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_flatMap,List.map_map]
  congr 1
  funext q
  apply List.map_congr_left
  exact h q

private def chooseE : List Pick :=
  bits.flatMap fun s => bits.flatMap fun x => bits.map fun y => .e s x y

private theorem partBE :
    part p w K be choicesB = part p w K r choicesB ∧
    part p w K be chooseE = part p w K r chooseE := by
  constructor
  · apply part_eq
    intro q d h
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    rw [Pick.finish,Pick.finish,swap_b]
  · apply part_eq
    intro q d h
    obtain ⟨s,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨x,_,v⟩ := List.mem_flatMap.mp u
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
    rw [Pick.finish,Pick.finish,swap_e]

private theorem partC (k : Conserved K) :
    part p w K be (choicesC true) = part p w K l (choicesC true) ∧
    part p w K c (choicesC true) = part p w K r (choicesC true) := by
  constructor
  · apply part_eq
    intro q d h
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact (switch_c p w K k q x y).1
  · apply part_eq
    intro q d h
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact (switch_c p w K k q x y).2

private theorem partD :
    part p w K i (bits.map .d) = part p w K r (bits.map .d) := by
  apply part_eq
  intro q d h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  rw [Pick.finish,Pick.finish,cyc_d]

private lemma triple (m n o : List ℕ) (ds : List Pick) :
    integrals (attach [m,n,o] ds) w p K = part p w K m ds + (part p w K n ds +
        part p w K o ds) := by
  simp only [part,integrals,attach,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.sum_append]

private lemma joined (S V : List Item) :
    integrals (S ++ V) w p K = integrals S w p K + integrals V w p K := by
  simp only [integrals,List.map_append,List.sum_append]

def cyclicLedger : List Item :=
  attach Attach.cyclic choicesB ++ attach Attach.cyclic (choicesC true) ++
    attach [[2,0,1,3]] (bits.map .d) ++
    attach Attach.cyclic (bits.flatMap fun s => bits.flatMap fun x => bits.map fun y => .e s x y)

/-- Relabel the three hard positions; no momentum limit or positivity
is required. The c-row swaps its two SK sites together with the legs. -/
theorem cyclic_eq (k : Conserved K) :
    integrals Window.single w p K = integrals cyclicLedger w p K := by
  rw [Window.single,cyclicLedger]
  simp only [joined]
  change integrals (attach [i,be,l] choicesB) w p K +
    integrals (attach [i,be,c] (choicesC true)) w p K +
    part p w K i (bits.map .d) + integrals (attach [i,be,l] chooseE) w p K =
    integrals (attach [i,l,r] choicesB) w p K +
    integrals (attach [i,l,r] (choicesC true)) w p K +
    part p w K r (bits.map .d) + integrals (attach [i,l,r] chooseE) w p K
  obtain ⟨b,e⟩ := partBE p w K
  obtain ⟨x,y⟩ := partC p w K k
  simp only [triple,b,e,x,y,partD]
  abel

theorem selected_cyclic (k : Conserved K) :
    integrals (Selection.selected Selection.fourth Link.full) w p K =
      integrals cyclicLedger w p K := by
  rw [Selection.prove.bc.comparison]
  exact cyclic_eq p w K k

theorem dyson_cyclic {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (k : Conserved K) (r : Regular Window.single K) :
    orders (Selection.selected Selection.fourth Link.full) w p (f 0) K =
      integrals cyclicLedger w p K := by
  rw [Selection.prove.bc.comparison]
  exact (assemble h Window.single w K r).2.trans (cyclic_eq p w K k)

end MWZ.GeneralB
