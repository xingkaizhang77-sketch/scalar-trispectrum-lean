module
import all Clock.SoftRetarded
public import MWZ.StripLight
/-! The difference of the two hard mixing lines is a retarded strip integral.
Its lower endpoint is the attachment time and the upper endpoint is the
same late cutoff for both vertex assignments. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

variable {v : ℝ} {F : Wave}
abbrev control (G : ℝ × ℝ → ℂ) := G =O[sector] fun z => Real.sqrt (-z.1)

lemma density_bound {k : ℝ} {u du : Wave} (ht : Free k (Δ v) u du) (hv : v ≠ 0) (hq : quad F) :
    control (fun z => ∫ t in z.1..z.2, density u F t) := by
  obtain ⟨b,C,hb,hC,e⟩ := estimate ht hv hq
  apply IsBigO.of_bound (2*C)
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT hb),upper.eventually self_mem_nhdsWithin,
    le] with z hx hd h
  have hn : z.2 < 0 := hd
  have B := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mp (maj_int C z.1)
  have a : IntervalIntegrable (maj C) volume z.1 z.2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (B.mono_set (Icc_subset_Icc_right hn.le))
  apply le_trans _ (show (∫ t in z.1..z.2, maj C t) ≤ (2*C) * ‖Real.sqrt (-z.1)‖ from ?_)
  · apply intervalIntegral.norm_integral_le_of_norm_le h _ a
    exact .of_forall fun t ht => e t ⟨hx.1.trans ht.1,ht.2.trans_lt hn⟩
  · have d := intervalIntegral.integral_add_adjacent_intervals a (maj_int C z.2)
    rw [maj_eval,maj_eval] at d
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← d]
    exact le_add_of_nonneg_right (by positivity)


variable {k m a : ℝ} {u du g dg : Wave}
lemma pair (hu : Free k (Δ m) u du) (hg : Free k (Δ m) g dg)
    (hm : m≠0) (hq : quad F) :
    rank 2 (fun x => u x.1 * MWZ.Late.J g F x.1 x.2) := by
  obtain ⟨A,hA,r⟩ := (density_bound hg hm hq).exists_pos
  obtain ⟨B,hB,w⟩ := (free_control hu hm (-1)).1
  apply IsBigO.of_bound (B*A)
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)),r.bound] with x h hx
  rw [norm_mul]
  apply (mul_le_mul (w x.1 h.1.le h.2) hx (norm_nonneg _) (by positivity)).trans
  have hn := neg_pos.mpr h.2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (sq_nonneg _),
    pow_succ (-x.1) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le]
  apply le_of_eq
  linear_combination -B*x.1*A * Real.sq_sqrt hn.le

lemma packet_diff (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0)
    (l : ℝ) (B : ℂ) {z : ℂ} (U V : Q z) :
    let P := MWZ.Late.line L hm ha l (fixed B) U V
    rank 2 (fun x => P.atSK true x.2 x.1 - P.atSK false x.2 x.1) := by
  intro P
  have h : quad (modulate l U - modulate l V) := by
    apply ((residual k l m U).sub (residual k l m V)).congr_left
    intro t
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  have f := ((rankZero (oscGood (-l)).2).mul
    ((pair L.hv L.hu hm h).sub (pair L.hu L.hv hm h))).scale B
  apply f.same
  filter_upwards [lower.eventually self_mem_nhdsWithin,upper.eventually self_mem_nhdsWithin]
    with x hx hd
  have a₁ := Jsplit L.hv (rmod l U) ha hd hx
  have a₂ := Jsplit L.hu (rmod l V) ha hd hx
  have b₁ := Jdiff L.hu (rmod l U) (rmod l V) hx hd
  have b₂ := Jdiff L.hv (rmod l U) (rmod l V) hx hd
  unfold MWZ.Late.J at a₁ a₂ b₁ b₂
  unfold P
  rw [line_sk L hm ha l (fixed B) U V true hd hx,
    line_sk L hm ha l (fixed B) U V false hd hx]
  simp only [fixed,MWZ.Late.sk,ite_true,Bool.false_eq_true,ite_false,SoftRetarded.plus,SoftRetarded.minus,
    MWZ.Late.J,b₁,b₂,a₁,a₂]
  ring

lemma edge (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0)
    (l : ℝ) (B : ℂ) {z : ℂ} (U V : Q z) :
    let P := MWZ.Late.line L hm ha l (fixed B) U V
    rank 1 (fun x => P.atSK true x.2 x.1 - B*weight l m 1 z) := by
  intro P
  have r := (remInt L.hu hm ha l U V).bd
  have t := (edge_zero.mp (oscMode L.hv hm l).property).comp_tendsto lower
  have f : rank 1 (fun x => (remInt L.hu hm ha l U V).f x.2 * (oscMode L.hv hm l).val.f x.1) := by
    unfold rank
    simpa using (r.comp_tendsto upper).mul t
  have g : rank 1 (fun x => (turn L hm ha l U).val.f x.1 - weight l m 1 z) := by
    unfold rank
    simp only [pow_one]
    exact (show (fun x => (turn L hm ha l U).val.f x - weight l m 1 z)
      =O[future] fun t => t from (turn L hm ha l U).property).comp_tendsto lower
  apply ((g.add f).scale B).same
  filter_upwards with x
  simp only [P,MWZ.Late.line,Packet.atSK,fixed,ite_true,W.times]
  ring
end MWZ.Strip
