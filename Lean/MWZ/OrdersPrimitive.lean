module
public import MWZ.OrdersClosing
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum (pos0)
def total (f C : Wave) (w : Cutoffs) :=
  (∫ t in -w.b..-w.a, f t) + C (-w.b)

variable {f C : Wave} (h : Control f)
lemma total_eq {r x : ℝ} (hr : 0<r) (hx : 0<x) :
    sampleAt (total f C) r x = (∫ t in r..x, f t) + C r := by
  rw [sampleAt, dite_eq_left ⟨hr,hx⟩,total,neg_neg,neg_neg]
include h
lemma total_diff {r x : ℝ} (hr : 0<r) (hx : 0<x) :
    HasDerivAt (sampleAt (total f C) r) (f x) x := by
  have c := h.reg
  have i := intervalIntegral.integral_hasDerivAt_right
    ((c.mono (General.uIcc_subset_Ioi hr hx)).intervalIntegrable (μ:=volume))
    (c.stronglyMeasurableAtFilter isOpen_Ioi x hx) (c.continuousAt (Ioi_mem_nhds hx))
  apply (i.add_const (C r)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht using total_eq hr ht

lemma weighted_id (e : ℝ) {r T : ℝ} (hr : 0<r) (ht : 0<T) :
    mean (total f C) e (-T,-r) =
      quantity f C e (-T,-r) + (damping e r-1)*C r := by
  let F := sampleAt (total f C) r
  have a := General.uIcc_subset_Ioi hr ht
  have c : ContinuousOn F (uIcc r T) := fun x hx =>
    (total_diff h hr (a hx)).continuousAt.continuousWithinAt
  have s : IntervalIntegrable (fun t => weightAt e t * F t) volume r T :=
    ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable
  have i := ((h.cont e).mono a).intervalIntegrable (μ:=volume)
  have d (x : ℝ) (hx : x∈uIcc r T) : HasDerivAt (damping e*F)
      (damping e x*f x - weightAt e x*F x) x := by
    apply ((damping_deriv e x).mul (total_diff h hr (a hx))).congr_deriv
    unfold F;ring
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt d (i.sub s)
  have z : F r = C r := by simp [F,total_eq hr hr]
  rw [intervalIntegral.integral_sub i s,Pi.mul_apply,Pi.mul_apply,z] at b
  simp only [mean,quantity,neg_neg]
  unfold F at b
  linear_combination -b

lemma weighted_stable {z : ℂ} (a : Reads (total f C) z)
    (j : ∀ e, 0<e → Tendsto (fun r => (damping e r-1)*C r) pos0 (𝓝 0)) :
    Stable (total f C) z := by
  refine ⟨fun r hr t ht => (total_diff h hr (hr.trans_le ht)).continuousAt.continuousWithinAt,?_⟩
  have g := Timed (f:=fun e b => (damping e (-b)-1)*C (-b))
    (g:=fun _ => 0) (u:=fun _ => 0)
    (fun e he => (j e he).comp neg_of_future) tendsto_const_nhds
    (fun r _ => by
      have c : Continuous (fun e => (damping e (-r)-1)*C (-r)) := by unfold damping;fun_prop
      simpa [damping] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) tendsto_const_nhds
  have m : Proven (quantity f C) z := by
    apply h.complete
    obtain ⟨L,u,v⟩ := a.2
    refine ⟨L,?_,v⟩
    intro e he
    have t := (u e he).sub (j e he)
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [←mean_eq,diagonal,weighted_id h e (mem_Ioi.mp hr) (inv_pos.mpr (mem_Ioi.mp hr)),
      add_sub_cancel_right]
  have w := m.add g
  rw [add_zero] at w
  apply w.congr
  intro e _ T r ht _ hr
  simpa only [neg_neg] using (weighted_id (C:=C) h e (neg_pos.mpr hr)
    (neg_pos.mpr (ht.trans neg_one_lt_zero))).symm
end MWZ.Orders
