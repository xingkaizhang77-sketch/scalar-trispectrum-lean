module
public import MWZ.LinkCross
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
/-- Keep both Wick paths of C in a single Dyson input. Here both
the current labels and the two mixing labels are ordered. -/
def fullC : Places := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[1,0,2,3],[1,0,3,2],[2,0,3,1]]
def full : List Item :=
  Window.attach blocksA picksA ++ Window.attach blocksB picksB ++
  Window.attach fullC (choicesC true) ++
  Window.attach blocksD picksD ++ Window.attach blocksE picksE

set_option maxHeartbeats 8500000 in
theorem inventory_full :
    fullC.Perm ((List.range 4).permutations'.filter fun r =>
      decide (r.getD 0 0 < r.getD 2 2) && decide (r.getD 1 1 < r.getD 3 3)) ∧
    full.Nodup ∧ full.length = 358 ∧ (∀ i ∈ full, validPlace i.place) := by
  decide +kernel

variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}

theorem expandC (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    canonicalOrders w M (f 0) (mom X.p X.q X.r X.s) (Window.attach fullC (choicesC true)) =
    foldC (startC w M (f 0)) X.p X.q X.r X.s := by
  have a : canonicalOrders w M (f 0) (mom X.p X.q X.r X.s) (Window.attach fullC (choicesC true)) =
      tally fullC (twoC w M (f 0)) (mom X.p X.q X.r X.s) := by
    apply block
    intro z i j u v
    simp [choicesC,bits,twoC,Fintype.sum_prod_type]
    ac_rfl
  rw [a]
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have hqr : 0 < mag (X.q+X.r) := X.nonzero _ (by simp)
  have hqs : 0 < mag (X.q+X.s) := X.nonzero _ (by simp)
  have hrs : 0 < mag (X.r+X.s) := X.nonzero _ (by simp)
  have hqp : 0 < mag (X.q+X.p) := by rw [add_comm]; exact hpq
  have hrp : 0 < mag (X.r+X.p) := by rw [add_comm]; exact hpr
  have hrq : 0 < mag (X.r+X.q) := by rw [add_comm]; exact hqr
  change (twoC w M (f 0) true X.p X.q X.r X.s + twoC w M (f 0) false X.p X.q X.r X.s) + (
     (twoC w M (f 0) true X.p X.q X.s X.r + twoC w M (f 0) false X.p X.q X.s X.r) + (
     (twoC w M (f 0) true X.p X.r X.q X.s + twoC w M (f 0) false X.p X.r X.q X.s) + (
     (twoC w M (f 0) true X.q X.p X.r X.s + twoC w M (f 0) false X.q X.p X.r X.s) + (
     (twoC w M (f 0) true X.q X.p X.s X.r + twoC w M (f 0) false X.q X.p X.s X.r) + (
     (twoC w M (f 0) true X.r X.p X.s X.q + twoC w M (f 0) false X.r X.p X.s X.q) + 0))))) = _
  simp only [crossedC h w X.p X.q X.r X.s hq hs hpq hps,
    crossedC h w X.p X.q X.s X.r hq hr hpq hpr,
    crossedC h w X.p X.r X.q X.s hr hs hpr hps,
    crossedC h w X.q X.p X.r X.s hp hs hqp hqs,
    crossedC h w X.q X.p X.s X.r hp hr hqp hqr,
    crossedC h w X.r X.p X.s X.q hp hq hrp hrq,
    Bool.not_false,Bool.not_true,add_zero,foldC]
  ac_rfl

theorem full_eq (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    orders full w M (f 0) (mom X.p X.q X.r X.s) = mixed w M (f 0) X.p X.q X.r X.s := by
  refine Eq.trans (b := canonicalOrders w M (f 0) (mom X.p X.q X.r X.s) full) ?_ ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact read_canon h w _ _ _ (permitted _ (routes X) i (inventory_full.2.2.2 i hi))
  simp only [full,block_add,readA,readB,expandC h w X,readD,readE,mixed,foldAll]

theorem section62 (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    Result full w M (f 0) (mom X.p X.q X.r X.s) :=
  assemble h full w _ (fun i hi => permitted _ (routes X) i (inventory_full.2.2.2 i hi))

theorem two_ledgers (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    orders full w M (f 0) (mom X.p X.q X.r X.s) =
    orders ledger w M (f 0) (mom X.p X.q X.r X.s) :=
  (full_eq h w X).trans (ledger_eq h w X).symm
end MWZ.Link
