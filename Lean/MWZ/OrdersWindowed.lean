module
public import MWZ.OrdersMain
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Spectrum (pos0)
open MWZ.Window MWZ.External

variable {W : Wave} {A : ℂ}
def Harmonic (W : Wave) :=
  ∀ e : ℝ, 0 < e → IntegrableOn (fun t => damping e (-t)*W t) (Iio 0)
lemma strong (hw : Bulk.Reg W) (i : Harmonic W) (h : Reads (fun w => ∫ t in w.a..w.b, W t) A) :
    Stable (fun w => ∫ t in w.a..w.b, W t) A := by
  have v := hw.comp (continuous_neg.continuousOn (s:=Ioi 0)) fun _ ht => neg_lt_zero.mpr ht
  have d (r : ℝ) (hr : 0<r) (x : ℝ) (hx : 0<x) :
      HasDerivAt (sampleAt (fun w => ∫ t in w.a..w.b, W t) r) (W (-x)) x := by
    have z := intervalIntegral.integral_hasDerivAt_right
      ((v.mono (General.uIcc_subset_Ioi hr hx)).intervalIntegrable (μ:=volume))
      (v.stronglyMeasurableAtFilter isOpen_Ioi x hx) (v.continuousAt (Ioi_mem_nhds hx))
    apply z.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [sampleAt,dite_eq_left ⟨hr,ht⟩]
    exact (intervalIntegral.integral_comp_neg W).symm
  refine ⟨fun r hr t ht => (d r hr t (hr.trans_le ht)).continuousAt.continuousWithinAt,?_⟩
  obtain ⟨G,b,c⟩ := h.2
  have l : Tendsto (fun e => ∫ t in Iio (0:ℝ), damping e (-t)*W t) pos0 (𝓝 A) := by
    apply c.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact tendsto_nhds_unique (b e he) (ExchangeDirect.from_window hw (i e he))
  apply (ordinary (W:=fun e t => damping e (-t)*W t)
    (by intros; simp [damping]) i l).congr
  intro e _ T r ht _ hn
  let F := sampleAt (fun w => ∫ t in w.a..w.b, W t) (-r)
  have hr := neg_pos.mpr hn
  have hu := neg_pos.mpr (ht.trans neg_one_lt_zero)
  have a := General.uIcc_subset_Ioi hr hu
  have c : ContinuousOn F (uIcc (-r) (-T)) := fun x hx =>
    (d _ hr x (a hx)).continuousAt.continuousWithinAt
  have s : IntervalIntegrable (fun t => weightAt e t * F t) volume (-r) (-T) :=
    ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable
  have b : IntervalIntegrable (fun x => damping e x*W (-x)) volume (-r) (-T) := (((show Continuous (damping e) by unfold damping;fun_prop).continuousOn.mul
    (v.mono a)).intervalIntegrable (μ:=volume))
  have f (x : ℝ) (hx : x∈uIcc (-r) (-T)) : HasDerivAt (damping e*F)
      (damping e x*W (-x) - weightAt e x*F x) x := by
    apply ((damping_deriv e x).mul (d _ hr x (a hx))).congr_deriv
    unfold F;ring
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt f (b.sub s)
  have z : F (-r) = 0 := by simp [F,sampleAt,hr]
  rw [intervalIntegral.integral_sub b s,Pi.mul_apply,Pi.mul_apply,z,mul_zero,sub_zero] at u
  simp only [mean]
  have q := intervalIntegral.integral_comp_neg (fun t => damping e (-t)*W t) (a:=-r) (b:=-T)
  simp only [neg_neg] at q
  rw [←q]
  exact sub_eq_iff_eq_add.mp u

end MWZ.Orders.Windowed
