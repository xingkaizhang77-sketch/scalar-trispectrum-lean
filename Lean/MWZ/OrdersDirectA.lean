module
public import MWZ.OrdersPower
public import MWZ.OrdersDiff
public import MWZ.GeneralPrescription
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.General MWZ.Window

def quantity (g C : Wave) : Field := fun e w =>
  (∫ x in -w.2..-w.1, damping e x * g x) + C (-w.2)

theorem Control.complete {f C : Wave} {L : ℂ} (c : Control f)
    (h : Evaluates (fun e r => quantity f C e (diagonal r)) L) :
    Proven (quantity f C) L := by
  have eq (e : ℝ) : integral (fun t => damping e (-t) * f (-t)) (fun b => C (-b)) =
      quantity f C e := by
    funext w
    simp only [integral,quantity,intervalIntegral.integral_comp_neg (fun t => damping e t * f t)]
  obtain ⟨l,i,z⟩ := h
  have a : (fun e => integral (fun t => damping e (-t)*f (-t)) (fun b => C (-b))) =
      quantity f C := funext eq
  rw [←a]
  refine switched c.test ?_ z
  intro e he
  rw [eq]
  have d := intervalIntegral_tendsto_integral_Ioi 1 (c.remote he) (tendsto_id (x:=atTop))
  have b : Tendsto (fun v : ℝ × ℝ => -v.2) Tilt.ends pos0 := neg_of_future.comp tendsto_snd
  have u : Tendsto (fun v : ℝ × ℝ => -v.1) Tilt.ends atTop := tendsto_neg_atBot_atTop.comp tendsto_fst
  have r := ((i e he).comp b).add ((d.comp u).sub (d.comp (tendsto_inv_nhdsGT_zero.comp b)))
  rw [sub_self,add_zero] at r
  apply r.congr'
  filter_upwards [Tilt.allowed_ends] with w hw
  have s := neg_pos.mpr hw.2
  have k (a : ℝ) (ha : 0<a) := intervalIntegral.integral_add_adjacent_intervals
    (((c.cont e).mono (uIcc_subset_Ioi s one_pos)).intervalIntegrable (μ:=volume))
    (((c.cont e).mono (uIcc_subset_Ioi one_pos ha)).intervalIntegrable)
  simp only [Function.comp_apply,quantity,diagonal,id_eq,neg_neg]
  rw [← k _ (inv_pos.mpr s),← k _ (neg_pos.mpr hw.1)]
  abel

theorem directA (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Proven (quantity (fun x => (-1/(↑(-x):ℂ))^4 * directFn p i j q a v (-x))
      (counter p i j q a v)) (momentValue p q a v (mag i) (mag j) (scalar i j)) := by
  apply Control.complete
  · have l := (axis a hi hj).1
    let w := Clock.s (Window.Split.freq p q + v)
    apply Control.congr (f:=General.kernel p (mag i) (mag j) (scalar i j) q a v)
    · exact ((((Control.vertex _ l).scale _).add
        ((Control.moment (z:=w+2) (by norm_num [w,Clock.s,ix]) l).scale _)
        |>.add ((Control.moment (z:=w+3) (by norm_num [w,Clock.s,ix]) l).scale _)
        |>.add ((Control.moment (z:=w+4) (by norm_num [w,Clock.s,ix]) l).scale _))).scale _
    intro x hx
    simpa using direct_density p hi hj q a v (neg_neg_of_pos (mem_Ioi.mp hx))
  apply (projected_direct p hi hj q a v).congr
  intro e r _ _
  simp only [quantity,diagonal,directReg,counter,neg_neg]
end MWZ.Orders
