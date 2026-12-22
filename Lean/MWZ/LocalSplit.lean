module
public import MWZ.LocalColumn
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {K : Mom} {s d D : ℝ}
def off (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool, products p.m (rawAt l p (K 0) (K 1) q)
    (rawAt r p (K 2) (K 3) (!q)) (flipAt K)

lemma weld (hs : 0<s) (h : ∀ i : ℕ, i<4 → 0<mag (K i)) :
    sew (stub w p s) K (flipAt K) =
    diagonal p s K w w + off p K w w := by
  rw [sew,diagonal,Finset.sum_comm,off,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [actual w p (h 0 (by decide)) (h 1 (by decide)) q hs,
    actual w p (h 2 (by decide)) (h 3 (by decide)) (!q) hs,labels]
  rfl

lemma equal_correction (hs : 0<s) (h : ∀ i : ℕ, i<4 → 0<mag (K i)) :
    tie w p s K = tie w p 1 K := by
  unfold tie
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [direct_only w p _ _ q hs,mixed_only w p (h 0 (by decide)) (h 1 (by decide)) (!q) hs,
    direct_only w p _ _ q one_pos,mixed_only w p (h 0 (by decide)) (h 1 (by decide)) (!q) one_pos]
  simp only [labels,add_sub_add_left_eq_sub]

def constantPart (K : Mom) :=
  off p K w w + timeOrder w p K +
    if mag (K 0)+mag (K 1)=mag (K 2)+mag (K 3) then tie w p 1 K else 0

theorem split_channel (hs : 0<s) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0) :
    leadingOrders collapsed w p s K = diagonal p s K w w + constantPart w p K := by
  have h (i : ℕ) (hi : i<4) := hd.trans_le (B i hi).1
  rw [separated w p hs hd B C,collect_all,weld w p hs h,equal_correction w p hs h,constantPart]
  abel
end MWZ.Local
