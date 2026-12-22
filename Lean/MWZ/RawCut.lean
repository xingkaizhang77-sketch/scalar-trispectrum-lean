module
public import MWZ.RawBlock
/-! Book the direct subtraction once and subtract it once from the
uncut ordering. This identity holds before either endpoint average. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def direct (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool, if flipAt K then
    products p.m (rawAt l p (K 0) (K 1) q) (ctOnly p (K 3) (!q) r) true
  else
    products p.m (ctOnly p (K 1) q l) (rawAt r p (K 2) (K 3) (!q)) false

def factor (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool, products p.m (actual p (K 0) (K 1) q l)
    (actual p (K 2) (K 3) (!q) r) (flipAt K)

def kept (s : ℝ) (K : Mom) (l r : Cutoffs) :=
  factor p K l r + Probe.diagonal p s K l r

def remainder (w : Cutoffs) (K : Mom) :=
  timeOrder w p K +
    (if mag (K 0)+mag (K 1)=mag (K 2)+mag (K 3) then tie w p 1 K else 0) -
      direct p K w w

lemma once (K : Mom) (l r : Cutoffs) :
    factor p K l r = Local.off p K l r + direct p K l r := by
  rw [factor,Local.off,direct,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold actual
  cases flipAt K
  · rw [sum_right _ _ _ _ (balanced p _ _ _),ite_eq_right (by decide)]
    simp only [products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [tensor,column,Pi.add_apply,ite_false,Bool.false_eq_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · rw [sum_left _ _ _ _ (balanced p _ _ _),ite_eq_left rfl]
    simp only [products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [tensor,column,Pi.add_apply,ite_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring

open MWZ.Window.Late
theorem trees (w : Cutoffs) (K : Mom) {s : ℝ} (hs : 0<s) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0) :
    leadingOrders collapsed w p s K = kept p s K w w + remainder p w K := by
  rw [split_channel w p hs hd B C,kept,once,constantPart,remainder]
  abel

include H in
theorem action (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs) :
    Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - kept p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (remainder p w (X 0) + Link.complementary w p (X 0))) := by
  have t := (Local.all_soft p H g pot hg w).add_const
    (Local.earlier p (X 0) w w - direct p (X 0) w w)
  rw [show remaining p w (X 0) + (Local.earlier p (X 0) w w - direct p (X 0) w w) =
    remainder p w (X 0) + Link.complementary w p (X 0) by
      unfold remaining ordering remainder; abel] at t
  apply t.congr
  intro s
  rw [Local.four,Local.edge_eq,kept,once]
  abel
end MWZ.Common
