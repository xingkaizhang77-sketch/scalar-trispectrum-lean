module
public import MWZ.TriadProbe
/-! In the measured outer integral the two ends of the hard propagator
need not be on the same side of the restricted source interval. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.External MWZ.Window Clock.Bulk.SK Clock.Bulk.SK.OuterCut

lemma time_order {r z : ℂ} (c : Cutoffs) (D : Kernel r z) {F : Wave} (hf : Bulk.Reg F) :
    Bulk.Reg (ordered c.a c.b D F) := by
  have cv := density_cont D.hv hf
  have cu := density_cont D.hu hf
  have l : Bulk.Reg (left c.a D.A D.v F) := by
    intro x hx
    exact ((intervalIntegral.integral_hasDerivAt_right ((cv.mono (negInterval c.ha hx)).intervalIntegrable)
      (cv.stronglyMeasurableAtFilter isOpen_Iio x hx)
      (cv.continuousAt (Iio_mem_nhds hx))).const_add D.A).continuousAt.continuousWithinAt
  have t : Bulk.Reg (InIn.right c.b D.B D.u F) := by
    intro x hx
    exact ((intervalIntegral.integral_hasDerivAt_left ((cu.mono (negInterval hx c.hb)).intervalIntegrable)
      (cu.stronglyMeasurableAtFilter isOpen_Iio x hx)
      (cu.continuousAt (Iio_mem_nhds hx))).const_add D.B).continuousAt.continuousWithinAt
  have h : Continuous (clip c.a c.b) := by unfold clip;fun_prop
  have n (x : ℝ) : clip c.a c.b x ∈ Iio 0 := max_lt c.ha (min_lt_of_right_lt c.hb)
  have u : Bulk.Reg D.u := fun x hx => (D.hu.d _ hx).continuousAt.continuousWithinAt
  have v : Bulk.Reg D.v := fun x hx => (D.hv.d _ hx).continuousAt.continuousWithinAt
  exact (u.mul (l.comp_continuous h n).continuousOn).add (v.mul (t.comp_continuous h n).continuousOn)

lemma metric (j : ℕ) : Bulk.Reg (fun t => (-1/(t:ℂ))^j) :=
  (continuousOn_const.div continuous_ofReal.continuousOn fun _ h => ofReal_ne_zero.mpr
    (mem_Iio.mp h).ne).pow _

def segment (p : Model) (v : ℝ) (b : Bool) (x y : ℝ) (W : Wave) :=
  read v (test p b (Ioc x y) W)

variable {p : Model} {P : Bool → Wave} {v x y : ℝ} (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : v^2 = p.m^2) (b : Bool) (h : x≤y) (hy : y<0)
include hp ha hv h hy
theorem segment_eq {W : Wave} (hw : Bulk.Reg W) :
    segment p v b x y W = Triad.factor p v *
      ∫ t in x..y, W t * Bulk.power (Δ v) t := by
  have z : Bulk.Reg (Bulk.power (3/2)) :=
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  have f : Icc x y ⊆ Iio 0 := fun _ g => g.2.trans_lt hy
  have j : IntegrableOn (W * Bulk.power (3/2)) (Icc x y) := ((hw.mul z).mono f).integrableOn_Icc
  rw [segment,read,intervalIntegral.integral_of_le h]
  exact (weighted hp ha hv b measurableSet_Ioc (Ioc_subset_Icc_self.trans f) W
    (j.mono_set Ioc_subset_Icc_self)).limUnder_eq

lemma onto {D : Wave} (L : Leg) (hd : Bulk.Reg D) :
    segment p v b x y (fun t => (-1/(t:ℂ))^3 * L.v t * D t) =
      Triad.factor p v * ∫ t in x..y, lhs (Bulk.power (Δ v)) L.v D t := by
  erw [segment_eq hp ha hv b h hy (((metric 3).mul L.cv).mul hd)]
  apply congrArg
  apply intervalIntegral.integral_congr
  intro a _
  simp only [lhs,Pi.mul_apply]
  ring

lemma into {K F : Wave} (hk : Bulk.Reg K) (hf : Bulk.Reg F) :
    segment p v b x y (fun t => (-1/(t:ℂ))^4 * F t * K t) =
      Triad.factor p v * ∫ t in x..y, rhs (Bulk.power (Δ v)) K F t := by
  erw [segment_eq hp ha hv b h hy (((metric 4).mul hf).mul hk)]
  apply congrArg
  apply intervalIntegral.integral_congr
  intro a _
  simp only [rhs,Pi.mul_apply]
  ring
end MWZ.Triad
