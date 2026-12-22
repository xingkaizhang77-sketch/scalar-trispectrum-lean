module
public import MWZ.CutConj
/-! A finite identity with individually specified corrections. No
remainder is defined as the full answer minus the claimed signal. -/
open Filter Clock Clock.Bulk Clock.InIn MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late MWZ.Window.Split
abbrev Sides := Vec → Vec → Bool → Data

def inserts (F G H : Sides) (k : Mom) :=
  ∑ q : Bool, (tensor (H (k 0) (k 1) q) (F (k 2) (k 3) (!q)) (flipAt k) +
    tensor (G (k 0) (k 1) q) (H (k 2) (k 3) (!q)) (flipAt k))

lemma replace_one (F G H : Sides) (k : Mom)
    (a : ∀ q, F (k 0) (k 1) q = G (k 0) (k 1) q + H (k 0) (k 1) q)
    (b : ∀ q, F (k 2) (k 3) q = G (k 2) (k 3) q + H (k 2) (k 3) q) :
    sew F k (flipAt k) = sew G k (flipAt k) + inserts F G H k := by
  simp only [sew,inserts,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [a q,tensor_add]
  conv_lhs => lhs; rw [b (!q),add_tensor]
  abel

variable (w : Cutoffs) (p : Model) (ks e r : ℝ)
def flat (i j : Vec) (q : Bool) :=
  realEnd w p ks i j q - spatialEnd w p ks i j q
def rays (_i j : Vec) := Ray.branchRead p ks (mag j) e r

def surfaces := inserts (physicalHalf w p ks) (flat w p ks) (boundaryEnd w p ks)
def gradients := inserts (realEnd w p ks) (flat w p ks) (spatialEnd w p ks)
def changeWindow :=
  inserts (realEnd w p ks) (rays p ks e r) (realEnd w p ks - rays p ks e r)

variable {k : Mom}
theorem exact_split (hw : w.a ≤ w.b) (hr : 0 < r) (hs : r < 1) (hz : 0 < ks)
    (hj : 0 < mag (k 1)) (hl : 0 < mag (k 3)) (h : mag (k 0) = mag (k 1))
    (g : mag (k 2) = mag (k 3)) :
    halves w p ks k = Ray.rectangle p e r ks (mag (k 1)) (mag (k 3)) +
    changeWindow w p ks e r k - gradients w p ks k + surfaces w p ks k +
      (if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p ks k else 0) := by
  rw [physical_all w p hw hz hj hl h g,
    replace_one _ (flat w p ks) (boundaryEnd w p ks) k
      (ends w p hj ks) (ends w p hl ks)]
  have y := replace_one (realEnd w p ks) (flat w p ks) (spatialEnd w p ks) k
      (fun q => (sub_add_cancel _ _).symm) (fun q => (sub_add_cancel _ _).symm)
  have z := replace_one (realEnd w p ks) (rays p ks e r)
      (realEnd w p ks - rays p ks e r) k
      (fun q => (add_sub_cancel _ _).symm) (fun q => (add_sub_cancel _ _).symm)
  have u : sew (rays p ks e r) k (flipAt k) =
      Ray.rectangle p e r ks (mag (k 1)) (mag (k 3)) := by
    have b : flipAt k = decide (mag (k 3) < mag (k 1)) := by
      simp [flipAt,h,g,show mag (k 3)+mag (k 3) < mag (k 1)+mag (k 1) ↔
        mag (k 3) < mag (k 1) by constructor <;> intro <;> linarith]
    simp only [sew,Ray.rectangle,rays,Ray.mirror p e ks hj hr hs,Ray.mirror p e ks hl hr hs,b]
  rw [← u,surfaces,gradients,changeWindow,← z,y,add_sub_cancel_right]
end MWZ.Link
