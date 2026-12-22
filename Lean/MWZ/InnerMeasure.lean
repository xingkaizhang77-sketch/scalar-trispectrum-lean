module
public import MWZ.InnerPanel
/-! Convergence of the remaining later integral at fixed hard ratio. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Span MWZ.Wedge
variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a e : ℝ} (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)

open MWZ.Strip
include hk hl he he' eq in
theorem past :
    finishes (fun x => ∫ t in a/x.1..(-1:ℝ), Strip.integr p hi hj q ha s k l e x t) := by
  obtain ⟨C,hC,B⟩ := FutureRate.uniform p hi hj q ha
  obtain ⟨A,c,g⟩ := FutureRate.later_bound p q hk hl he he' s
  unfold finishes
  filter_upwards [B.curry,self_mem_nhdsWithin,(Wedge.early ha).eventually
    (eventually_lt_atBot (-1))] with h M hh d
  have v : 0<h := hh
  have u : a/h < -1 := d
  refine panel u (fun _ => -1) (Eventually.of_forall (fun _ => ⟨u.le,le_rfl⟩))
    (fun _ ht => Eventually.of_forall fun _ => ht.2.le) (A*C*Real.sqrt h) (by positivity) ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b hb
    exact (integr_reg p hi hj q ha eq s k l e (x:=(h,b)) ⟨v,hb.2⟩).mono (Icc_subset_Icc_right hb.1.le)
  · filter_upwards [M,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b m hb
    intro t ht
    have j : t<0 := by linarith [ht.2]
    have r : t ∈ Icc (a/h) b := ⟨ht.1,ht.2.trans hb.1.le⟩
    have w : ‖late p q s k l e t * Strip.kernel p hi hj q ha (h,b) t‖ ≤
        A*C*Real.sqrt h*t^2 := by
      simp only [Strip.kernel,norm_mul,Mean.unit p q v,one_mul]
      apply (mul_le_mul (g t j) (m t r) (norm_nonneg _) c).trans
      exact le_of_eq (by ring)
    rw [Strip.integr,weightTime,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,
      Real.norm_of_nonpos j.le]
    apply (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (1/(-t))^4)).trans
    rw [show (1/(-t))^4*(A*C*Real.sqrt h*t^2) = A*C*Real.sqrt h / t^2 by
      have n := j.ne;field_simp]
    exact div_le_self (by positivity) (by nlinarith [ht.2])
  · exact fun _ ht => Inner.integr p hi hj q ha s k l e v (by linarith [ht.2])

include hk hl he he' eq in
theorem future_part :
    finishes (fun x => (∫ t in (-1:ℝ)..x.2, Strip.integr p hi hj q ha s k l e x t) -
      diameter x.1 * Strip.coeff p q s i j k l e x.2) := by
  obtain ⟨C,hC,B⟩ := Strip.uniform p hi hj q ha
  obtain ⟨A,c,g⟩ := FutureRate.later_bound p q hk hl he he' s
  unfold finishes
  filter_upwards [B.curry,self_mem_nhdsWithin,(Wedge.early ha).eventually
    (eventually_le_atBot (-1))] with h M hh D
  have v : 0<h := hh
  have d : a/h ≤ -1 := D
  have z : (-1:ℝ)<0 := by norm_num
  let F := fun b t => Strip.integr p hi hj q ha s k l e (h,b) t -
    diameter h * Strip.primitive p q s i j k l e b t
  have u (b : ℝ) (hb : b<0) := (integr_reg p hi hj q ha eq s k l e (x:=(h,b)) ⟨v,hb⟩).mono
    (Icc_subset_Icc_left d)
  have H : has (fun b => ∫ t in (-1:ℝ)..b,F b t) := by
    refine panel (F:=F) z (fun b => b) ?_ ?_ (A*C*Real.sqrt h) (by positivity) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT z] with b hb using ⟨hb.1.le,hb.2.le⟩
    · intro t ht
      filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb using hb.1.le
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact (u b hb).sub (continuousOn_const.mul (prim_reg p q s i j k l e (b:=b) hb))
    · filter_upwards [M,self_mem_nhdsWithin] with b m hb
      intro t ht
      have j : t<0 := ht.2.trans_lt hb
      have f := m t ht
      simp only [F,Strip.integr,Strip.primitive]
      rw [mul_left_comm (diameter _),mul_left_comm (diameter _),← mul_sub,← mul_sub,
        weightTime,norm_mul,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,
        Real.norm_of_nonpos j.le]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul (g t j) f (norm_nonneg _) c) (by positivity : 0 ≤ (1/(-t))^4)).trans
      exact le_of_eq (by have k := j.ne;field_simp)
    · exact fun t ht => (Inner.integr p hi hj q ha s k l e v ht.2).sub
        ((Inner.primitive p q s i j k l e t).scale (diameter h))
  apply H.same
  filter_upwards [Ioo_mem_nhdsLT z] with b hb
  rw [Strip.coeff,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    ((u b hb.2).intervalIntegrable_of_Icc hb.1.le)
    (((prim_reg p q s i j k l e hb.2).intervalIntegrable_of_Icc hb.1.le).const_mul _)]

include hk hl he he' eq in
theorem each :
    finishes (fun x => Strip.measured p hi hj q ha s k l e x -
      diameter x.1 * Strip.coeff p q s i j k l e x.2) := by
  unfold finishes
  filter_upwards [Inner.past p hi hj q ha eq he he' hk hl s,
    Inner.future_part p hi hj q ha eq he he' hk hl s,self_mem_nhdsWithin,
    (Wedge.early ha).eventually (eventually_le_atBot (-1))] with h m n hh D
  apply (m.add n).same
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b hb
  have g := integr_reg p hi hj q ha eq s k l e (x:=(h,b)) ⟨hh,hb.2⟩
  have d : a/h ≤ -1 := D
  rw [← add_sub_assoc,intervalIntegral.integral_add_adjacent_intervals
    ((g.mono (Icc_subset_Icc_right hb.1.le)).intervalIntegrable_of_Icc d)
    ((g.mono (Icc_subset_Icc_left d)).intervalIntegrable_of_Icc hb.1.le)]
  rfl
end MWZ.Inner
