module
public import MWZ.SelectionScan

/-! Check that quotienting external placements does not change a cut
decision. The two C paths are disaggregated *before* the pair cut. -/
open Clock Clock.Bulk QFT.InIn
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window MWZ.Link
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

variable {n : ℕ}

def Stable (I : Labels) (L : Layout n) (s : Sides n) (both : Bool)
    (ps : Places) (orb : Labels → Places) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ orb p, ∀ G ∈ L.target, useGraph both G = true →
    hits I q s G = keep I L s both p

instance (I : Labels) (L : Layout n) (s : Sides n) (both : Bool)
    (ps : Places) (orb : Labels → Places) : Decidable (Stable I L s both ps orb) := by
  unfold Stable; infer_instance

theorem pair_stable :
    Stable pair A cutA true blocksA labelsA ∧
    Stable pair B cutB true blocksB labelsB ∧
    Stable pair C cutC false blocksC orbitSplitC ∧
    Stable pair D cutD true blocksD labelsD ∧
    Stable pair E cutE true blocksE permPair := by decide +kernel

theorem fourth_stable :
    Stable fourth A cutA true blocksA labelsA ∧
    Stable fourth B cutB true blocksB labelsB ∧
    Stable fourth C cutC true fullC labelsC ∧
    Stable fourth D cutD true blocksD labelsD ∧
    Stable fourth E cutE true blocksE permPair := by decide +kernel

theorem third_stable :
    Stable third T cutD true triT orbitT ∧
    Stable third U cutE true triU orbitU := by decide +kernel

/-- The exchanged routing in Link.bothC moves the two mixing slots.
Each orientation and each choice of derivatives is retained. -/
def exchange (p : Labels) : Labels :=
  [p.getD 0 0,p.getD 3 3,p.getD 2 2,p.getD 1 1]

def expandC : Item → List Item
  | ⟨p,q,.c x y true⟩ => [⟨p,q,.c x y false⟩,⟨exchange p,!q,.c y x false⟩]
  | i => [i]

/-- The split list contains each of the original two paths exactly once.
Use the decision on the actual path, including its own central cut. -/
theorem bothC_paths :
    ((attach fullC (choicesC true)).flatMap expandC).Perm (attach blocksC (choicesC false)) ∧
    ∀ p ∈ (List.range 4).permutations',
      C.target.map (hits pair p cutC) =
        [keep pair C cutC false p,keep pair C cutC false (exchange p)] ∧
      C.target.map (hits fourth p cutC) =
        [keep fourth C cutC false p,keep fourth C cutC false (exchange p)] := by
  decide +kernel

def swapU : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem symmetricU (p : Model) (k : Mom) (q x y : Bool) (a : Signs 3) (t : Times 3) :
    rhsU p (k ∘ Equiv.swap 1 2) (!q) y x (a ∘ swapU) (t ∘ swapU) = rhsU p k q x y a t := by
  have h0 : swapU 0 = 0 := by decide
  have h1 : swapU 1 = 2 := by decide
  have h2 : swapU 2 = 1 := by decide
  have f0 : Equiv.swap (1 : ℕ) 2 0 = 0 := by decide
  simp only [rhsU,prop,Dline,Function.comp_apply,h0,h1,h2,f0,
    Equiv.swap_apply_left,Equiv.swap_apply_right,Bool.not_not]
  ring

theorem symmetricT (p : Model) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool)
    (a : Signs 2) (t : Times 2) :
    rhsT p (k ∘ Equiv.swap 0 1) q x y a t = rhsT p k q x y a t := by
  have f2 : Equiv.swap (0 : ℕ) 1 2 = 2 := by decide
  have comm : scalar (k 1) (k 0) = scalar (k 0) (k 1) := by
    unfold scalar; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  cases x <;> simp only [rhsT,ins,factor,fac,Function.comp_apply,comm,f2,
    Equiv.swap_apply_left,Equiv.swap_apply_right] <;> ring

end MWZ.Selection
