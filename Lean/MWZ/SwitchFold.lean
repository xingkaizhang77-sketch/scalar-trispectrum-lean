module
public import MWZ.SwitchLimit
public import MWZ.EndBoth
/-! Equal BD weights allow the separate sign sums on each side.
Regroup exactly the physical graph list, including both charge routings. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed
variable {n : ℕ}
def signed (v : ℝ) (F : Weight n) (i : Fin n) :=
  ∑ a : Signs n, Split.moment w (tilt e F) i v a

lemma sum_signed (v : ℝ) (F : Weight n) (i : Fin n) :
    sumAt v (integral w e F i) = signed w e v F i := by
  rw [sumAt,integral,integral,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases a i <;> simp

def fold (k l : Vec) (q u : Bool) :=
  ∑ z : Order.Tag, Tilt.sumEnd p (!q) k l (fun _ => signed w e (index p.m u)) z

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 9500 in
theorem fold_exact (K : Mom) (s : ℝ) (u : Bool) :
    piece w p e K s true u =
      ∑ q : Bool, (amp s p.m true u * amp s p.m false u) *
        (fold w p e (K 0) (K 1) q u * fold w p e (K 2) (K 3) (!q) u) := by
  simp only [piece,collapsed,attach,Window.plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,entry,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    fold,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    Tilt.sumEnd,pair,ite_true,joinedAt,sum_signed,add_zero,add_mul,mul_add]
  ac_rfl
end MWZ.Switch
