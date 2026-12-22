module
public import MWZ.TraceWave
/-! Carry the separated homogeneous term through the real integral on
the opposite end. Every step in this file is at one common finite window. -/
open Complex Set MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) (q : Bool)
  {n : ℕ} {G : Weight n} (r : Fin n) (X : Block)

lemma emit_int (h : acceptable w G) (a : Signs n) :
    Integrable (fun t => G a t * emitted p X (a r) (t r)) (base (window w) n) := by
  apply on_box
  apply (h a).mul
  simp only [emitted,Fintype.sum_bool]
  exact (((power_reg w (index p.m (!true)) r).const_mul _).add
    ((power_reg w (index p.m (!false)) r).const_mul _))

lemma emit (h : acceptable w G) :
    against w G r (emitted p X) =
      ∑ u : Bool, deltaWeight p.m 1 u u * X true (index p.m u) *
        ∑ a, Split.moment w G r (index p.m (!u)) a := by
  simp only [against,emitted,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Split.moment,← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (f := fun u t => deltaWeight p.m 1 u u * X true (index p.m u) *
    (G a t * Bulk.power (Δ (index p.m (!u))) (t r))) (fun u _ => (on_box ((h a).mul
        (power_reg w (index p.m (!u)) r))).const_mul (deltaWeight p.m 1 u u * X true (index p.m u)))]
  apply integral_congr_ae
  filter_upwards with t
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

include hi hj in
lemma clean_int (h : acceptable w G) (a : Signs n) (x : Tag) (eq : mag i = mag j) :
    Integrable (fun t => G a t * clean w p i j q x (a r) (t r)) (base (window w) n) := by
  apply ((inside_int w p r hi hj q x h a).sub (moment_integral w p i j q x r h a)).congr
  filter_upwards [box_mem w] with t ht
  simp only [Pi.sub_apply,← at_time w p hj q (a r) (ht r (mem_univ _)) eq x,mul_sub]

lemma distribute (h : acceptable w G) (eq : mag i = mag j) :
    (∑ x : Tag, against w G r (clean w p i j q x)) =
      against w G r (residual p hi hj q w) -
      against w G r (emitted p (Flux.atStart p hj q w.a)) := by
  rw [eq_sub_iff_add_eq]
  simp only [against]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have i' := clean_int w p hi hj q r h a
  rw [← integral_finsetSum _ (fun x _ => i' x eq),
    ← integral_add (integrable_finsetSum _ (fun x _ => i' x eq)) (emit_int w p r _ h a)]
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [← Finset.mul_sum,at_vertex p hi hj q (a r) w eq (ht r (mem_univ _)).2]
  ring

variable {k l : Vec} (hk : 0 < mag k) (hl : 0 < mag l)
include hk hl in
lemma outer (z : Tag) (eq : mag i = mag j) :
    (∑ x : Tag, outsideTag w p k l (!q) z (clean w p i j q x)) =
      outsideTag w p k l (!q) z (residual p hi hj q w) -
      outsideTag w p k l (!q) z (emitted p (Flux.atStart p hj q w.a)) := by
  rcases z with a|⟨_|_,y⟩
  · exact distribute w p hi hj q 0 (direct_reg w p k l (!q) a) eq
  · exact distribute w p hi hj q 0 (mix_reg w p k l hl (!q) y) eq
  · exact distribute w p hi hj q 0 (mix_reg w p l k hk (!q) y) eq

include hk hl in
lemma output (z : Tag) :
    outsideTag w p k l (!q) z (emitted p X) =
      ∑ u : Bool, deltaWeight p.m 1 u u * X true (index p.m u) *
        rightValue w p k l (!q) (index p.m (!u)) z := by
  rcases z with a|⟨_|_,y⟩
  · exact emit w p 0 X (direct_reg w p k l (!q) a)
  · exact emit w p 0 X (mix_reg w p k l hl (!q) y)
  · exact emit w p 0 X (mix_reg w p l k hk (!q) y)

include hk hl in
lemma product (anti : ∀ v, X false v = -X true v) :
    (∑ z : Tag, outsideTag w p k l (!q) z (emitted p X)) =
      Local.products p.m X (Local.fp p k l (!q) w) false := by
  simp only [output w p q X hk hl]
  rw [Finset.sum_comm, Local.fp,Local.sum_right _ _ _ _ (Local.edge_sum p _ _ _ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, right_eq,← Flux.one,Flux.weights _ _ _ (anti _)]
end MWZ.Trace
