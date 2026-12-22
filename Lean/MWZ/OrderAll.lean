module
public import MWZ.OrderCases
/-! The same formula for either ordering of the two hard scales.
An exact tie uses the first external pair as reference. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
variable (w : Cutoffs) (p : Model)

lemma reverse_product (m : ℝ) (A B : Block) :
    products m A B true = products m B A false := by
  simp only [products,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  rw [add_comm]
  exact congrArg₂ _ (swap _ _ false) (swap _ _ false)

lemma reverse_prior (K : Mom) (hk : 0 < mag (K 0)) (hl : 0 < mag (K 1))
    (ord : mag (K 2) + mag (K 3) < mag (K 0) + mag (K 1)) :
    Local.earlier p K w w = entry w p (mirror K) (edgeEnd w p (mirror K)) := by
  have h : flipAt K = true := decide_eq_true ord
  have g : flipAt (mirror K) = false := decide_eq_false ord.not_gt
  rw [← prior w p (mirror K) hk hl ord.le]
  simp only [Local.earlier,h,g,ite_true,Bool.false_eq_true,ite_false,reverse_product,
    Fintype.sum_bool,Bool.not_false,Bool.not_true]
  rw [add_comm]
  rfl

def sortedMom (K : Mom) := if flipAt K then mirror K else K

theorem merged {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (hm : K 0+K 1+(K 2+K 3)=0) :
    Local.ordering p w K = entry w p (sortedMom K) (adjusted w p (sortedMom K)) := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  have z (ord : mag (K 0)+mag (K 1) ≤ mag (K 2)+mag (K 3)) :
      sortedMom K = K := ite_eq_right (by simp [flipAt,not_lt.mpr ord])
  rw [Local.ordering]
  rcases lt_trichotomy (mag (K 0)+mag (K 1)) (mag (K 2)+mag (K 3)) with e|e|e
  · rw [z e.le,ite_eq_right e.ne,add_zero,ledger w p hd hk hm e,
      prior w p K (h 2 (by decide)) (h 3 (by decide)) e.le,subtract w p hd hk]
  · rw [z e.le,ite_eq_left e,tie_ledger w p hd hk hm e,
      prior w p K (h 2 (by decide)) (h 3 (by decide)) e.le,subtract w p hd hk]
  · have f : flipAt K = true := decide_eq_true e
    rw [sortedMom,ite_eq_left f,ite_eq_right e.ne',add_zero,reverse_ledger w p hd hk hm e,
      reverse_prior w p K (h 0 (by decide)) (h 1 (by decide)) e,subtract w p hd (mirror_band hk)]

theorem all {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (hm : K 0+K 1+(K 2+K 3)=0) (eq : mag (K 0) = mag (K 1) ∧ mag (K 2) = mag (K 3)) :
    Local.ordering p w K = orderedRest w p (sortedMom K) := by
  rw [merged w p hd hk hm,sortedMom]
  split
  · exact result w p hd (mirror_band hk) eq.2
  · exact result w p hd hk eq.1
end MWZ.Order
