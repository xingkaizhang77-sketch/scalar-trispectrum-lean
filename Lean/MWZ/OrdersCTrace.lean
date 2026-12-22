module
public import MWZ.OrdersWindowB
import all Clock.ContactSurface
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.CPair
open MWZ.Spectrum (pos0)
variable {r m l : ℝ} {F G : Wave}

lemma trace {J : Cutoffs → ℂ} {x : ℂ} (h : Reads J x)
    (c : Bulk.Reg F) (j : Tendsto F future (𝓝 0))
    (e : ∀ w : Cutoffs, J w = F w.b - F w.a) : Stable J x := by
  have d : ContinuousOn (fun t => F (-t)) (Ioi (0:ℝ)) :=
    c.comp continuous_neg.continuousOn (fun _ ht => neg_lt_zero.mpr ht)
  have u : AtZero (fun t => F (-t)) := by
    refine ⟨d,ContinuousOn.intervalIntegrable ?_⟩
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rcases ht.1.eq_or_lt with k | b
    · subst t
      have n := (continuous_ofReal.continuousAt.tendsto (x:=(0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      have y : Tendsto (fun t : ℝ => -t) pos0 future := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨by simpa using ((tendsto_id (x:=pos0)).mono_right nhdsWithin_le_nhds).neg,
          Eventually.mono self_mem_nhdsWithin fun _ h => neg_lt_zero.mpr h⟩
      have q := n.mul (j.comp y)
      simp only [ofReal_zero,zero_mul,Function.comp_def] at q
      rw [continuousWithinAt_Icc_iff_Ici zero_lt_one]
      exact continuousWithinAt_Ioi_iff_Ici.mp (by simpa [ContinuousWithinAt] using q)
    exact (((continuous_ofReal.continuousOn.mul d).continuousAt (Ioi_mem_nhds b))).continuousWithinAt
  have a : Reads (fun w => F (- -w.a)) (-x) := by
    have z := (future_read F j).add (h.scale (-1))
    rw [neg_one_mul,zero_add] at z
    refine reads_window z ?_
    intro w _
    simp [e]
  have y := (Stable.future j).sub (u.stable a)
  rw [zero_sub,neg_neg] at y
  exact y.congr (fun w _ => by simpa using e w)

lemma temporal {J : Cutoffs → ℂ} {x : ℂ} (h : Reads J x) (c : Bulk.Reg F)
    (g : ∀ a, a<0 → IntervalIntegrable F volume a 0)
    (e : ∀ w : Cutoffs, J w = ∫ t in w.a..w.b, F t) : Stable J x := by
  let U : Wave := fun x => ∫ t in (0:ℝ)..x, F t
  have k : Bulk.Reg U := by
    intro x hx
    exact (intervalIntegral.integral_hasDerivAt_right (g x hx).symm
      (c.stronglyMeasurableAtFilter isOpen_Iio x hx)
      (c.continuousAt (Iio_mem_nhds hx))).continuousAt.continuousWithinAt
  have z := (intervalIntegral.continuousWithinAt_primitive (b₀:=0) (b₁:=(-1:ℝ)) (b₂:=0)
    (a:=0) (f:=F) (μ:=volume) (measure_singleton 0)
    (by norm_num;exact g _ neg_one_lt_zero)).tendsto
  rw [intervalIntegral.integral_same] at z
  refine trace h k (z.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT neg_one_lt_zero))) ?_
  intro w
  rw [e,eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (g _ w.ha).symm
    ((c.mono (negInterval w.ha w.hb)).intervalIntegrable)

lemma avg (l : ℝ) (hm : m≠0) (f : Bulk.Reg F) (g : Bulk.Reg G) (b : quad (F-G))
    {x : ℂ} (h : Reads (fun w => (w.window l m).avg F - (w.window l m).avg G) x) :
    Stable (fun w => (w.window l m).avg F - (w.window l m).avg G) x := by
  let P := Bulk.power (ix l)
  have a : Bulk.Reg P := fun _ hx => (power_deriv _ _ hx).continuousAt.continuousWithinAt
  have z : bounded P := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show P = Bulk.power (ix l) from rfl,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp ht))]
    simp [ix]
  have j := a.mul (f.sub g)
  refine temporal h (density_cont (Trace.free m) j)
    (fun _ ht => SoftRetarded.density_int (Trace.free m) hm j (z.times b) ht) ?_
  intro w
  have c {V : Wave} (v : Bulk.Reg V) : IntervalIntegrable (rhs (Bulk.power (Δ m)) V P) volume w.a w.b :=
    by
      apply ContinuousOn.intervalIntegrable
      have T : Bulk.Reg (Bulk.power (Δ m)) := fun _ hx => (power_deriv _ _ hx).continuousAt.continuousWithinAt
      exact (((((continuousOn_const (c:=(-1:ℂ))).div continuous_ofReal.continuousOn
        (fun _ hx => ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)).pow 4).mul a).mul T |>.mul v).mono
          (negInterval w.ha w.hb)
  dsimp only [Window.avg,Cutoffs.window]
  rw [←intervalIntegral.integral_sub (c f) (c g)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rhs,Pi.mul_apply,Pi.sub_apply,density,P,div_pow]
  ring
end MWZ.Orders.CPair
