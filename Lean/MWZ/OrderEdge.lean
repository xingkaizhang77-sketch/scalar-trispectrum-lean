module
public import MWZ.OrderLedger
/-! Distribute the actual endpoint correction over the same 98 routings. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
variable (w : Cutoffs) (p : Model) (i j : Vec) (q : Bool) (x : Tag) {n : ℕ}

def acceptable (G : Weight n) := ∀ a : Signs n, ContinuousOn (G a) (box w n)

lemma moment_integral {G : Weight n} (r : Fin n) (h : acceptable w G) (a : Signs n) :
    Integrable (fun t => G a t * field w p i j q x (a r) (t r)) (base (window w) n) := by
  apply on_box
  apply (h a).mul
  simp only [field,Fintype.sum_bool]
  exact (((power_reg w (index p.m (!true)) r).const_mul _).add
    ((power_reg w (index p.m (!false)) r).const_mul _))

lemma pair_integral {G : Weight n} (r : Fin n) (h : acceptable w G) :
    against w G r (field w p i j q x) =
      ∑ u : Bool, deltaWeight p.m 1 u u * side w p i j q (index p.m u) x *
        ∑ a, Split.moment w G r (index p.m (!u)) a := by
  simp only [against,field,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Split.moment,← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (f := fun u t => deltaWeight p.m 1 u u * side w p i j q (index p.m u) x *
    (G a t * Bulk.power (Δ (index p.m (!u))) (t r))) (fun u _ => (on_box ((h a).mul (power_reg w (index p.m (!u)) r))).const_mul
    (deltaWeight p.m 1 u u * side w p i j q (index p.m u) x))]
  apply integral_congr_ae
  filter_upwards with t
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma from_tag {k l : Vec} (hk : 0 < mag k) (hl : 0 < mag l) (b : Bool) (z : Tag) :
    outsideTag w p k l b z (field w p i j q x) =
      ∑ u : Bool, deltaWeight p.m 1 u u * side w p i j q (index p.m u) x *
        rightValue w p k l b (index p.m (!u)) z := by
  rcases z with a|⟨_|_,y⟩
  · exact pair_integral w p i j q x 0 (direct_reg w p k l b a)
  · exact pair_integral w p i j q x 0 (mix_reg w p k l hl b y)
  · exact pair_integral w p i j q x 0 (mix_reg w p l k hk b y)

theorem prior (K : Mom) (hk : 0 < mag (K 2)) (hl : 0 < mag (K 3))
    (ord : mag (K 0) + mag (K 1) ≤ mag (K 2) + mag (K 3)) :
    Local.earlier p K w w = entry w p K (edgeEnd w p K) := by
  have e : flipAt K = false := decide_eq_false (not_lt.mpr ord)
  simp only [Local.earlier,e,Bool.false_eq_true,ite_false,entry,edgeEnd,
    from_tag w p _ _ _ _ hk hl]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (f : Tag → Tag → Bool → ℂ) :
      (∑ r, ∑ s, ∑ u, f r s u) = ∑ u, ∑ r, ∑ s, f r s u := by
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  rw [h]
  unfold products
  refine Finset.sum_congr rfl fun u _ => ?_
  have z := edge_sum p (K 0) (K 1) b w (index p.m u)
  rw [sumAt,add_comm,add_eq_zero_iff_eq_neg] at z
  rw [← Flux.one,Flux.weights _ _ _ z,← edge_eq,← right_eq]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm
end MWZ.Order
