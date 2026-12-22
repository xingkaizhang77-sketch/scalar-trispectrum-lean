module
public import MWZ.OrdersSum

/-! The tilted kernel in Central.joint uses ε±i in the leg polynomial
itself. Its limits are taken before comparing with the two-arm average. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

lemma earlier {f : ℝ → Wave} {g : Wave} {x : ℂ}
    (l : ∀ e, 0<e → Tendsto (f e) atTop (𝓝 (g e))) (c : Tendsto g pos0 (𝓝 x)) :
    Proven (fun e w => f e (-w.1)) x := by
  have k (e : ℝ) (he : 0<e) : Tendsto (fun t => f e (-t)) atBot (𝓝 (g e)) :=
    (l e he).comp tendsto_neg_atBot_atTop
  refine ⟨⟨_,c,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨_,k e he,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    ⟨_,c,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨fun _ => g e,tendsto_const_nhds,.of_forall fun _ => k e he⟩⟩,
    ⟨fun _ => x,tendsto_const_nhds,.of_forall fun _ =>
    ⟨_,c,Eventually.mono self_mem_nhdsWithin fun e he => k e he⟩⟩,
    _,c,Eventually.mono self_mem_nhdsWithin fun e he => (k e he).comp tendsto_fst⟩

lemma switchedOnly {g : Wave} {x : ℂ} (c : Tendsto g pos0 (𝓝 x)) :
    Proven (fun e _ => g e) x :=
  earlier (f:=fun e _ => g e) (fun _ _ => tendsto_const_nhds) c

lemma linkedValue {F : Field} {x z : ℂ} {U : InIn.Reg}
    (a : Proven F x) (b : Evaluates U z)
    (q : ∀ e r, 0<r → r<1 → F e (diagonal r) = U e r) : Proven F z := by
  obtain ⟨f,l,h⟩ := a.linked
  obtain ⟨g,k,t⟩ := b
  have m : f =ᶠ[pos0] g := by
    filter_upwards [h,self_mem_nhdsWithin] with e r he
    apply tendsto_nhds_unique r
    apply (k e he).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using (q e x hx.1 hx.2).symm
  rwa [← tendsto_nhds_unique (l.congr' m) t]

namespace Axis
open MWZ.Orders.Sector (tilt_limit bound_M bar)
variable {y j : ℂ}

lemma side (hj : InIn.branch j) : j.re=0 ∧ j ∈ slitPlane := by
  rcases hj with rfl|rfl <;> simp [mem_slitPlane_iff]
def monomial (y j : ℂ) : Field := fun e w =>
  ∫ x in -w.2..-w.1, InIn.M y (tilt j e) x

lemma lower_limit (hy : 0<y.re) (hj : j.re=0) (r : ℝ) (hr : 0<r) :
    Tendsto (fun e => ∫ x in (0:ℝ)..r, InIn.M y (tilt j e) x) pos0
      (𝓝 (∫ x in (0:ℝ)..r, InIn.M y j x)) := by
  simp only [intervalIntegral.integral_of_le hr.le]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => ((Mcont _ _).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ?_ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (show -1<y.re-1 by linarith))) ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact bound_M (by simpa [tilt,hj] using (mem_Ioi.mp he).le) hx.1
  exact .of_forall fun x => tendsto_const_nhds.mul (((tilt_limit j).mul_const _).neg.cexp)

lemma lower_zero (hy : 0<y.re) {z : ℂ} (hz : 0≤z.re) :
    Tendsto (fun r => ∫ x in (0:ℝ)..(-r), InIn.M y z x) future (𝓝 0) := by
  have ii : IntervalIntegrable (InIn.M y z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (show -1<y.re-1 by linarith))).mono'
      (((Mcont _ _).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using bound_M hz hx.1
  have h := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
    (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := InIn.M y z)
    (measure_singleton 0) (by simpa using ii)).tendsto
  rw [intervalIntegral.integral_same] at h
  exact (h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))).comp neg_of_future

lemma moment (hy : 0<y.re) (hj : InIn.branch j) :
    Proven (monomial y j) (j^(-y) * Gamma y) := by
  have g (e : ℝ) (he : 0<e) : 0<(tilt j e).re := by simpa [tilt,(side hj).1]
  have a : Proven (fun e w => ∫ x in (0:ℝ)..(-w.1), InIn.M y (tilt j e) x)
      (j^(-y) * Gamma y) := by
    apply earlier (f:=fun e T => ∫ x in (0:ℝ)..T, InIn.M y (tilt j e) x) (g:=fun e => (tilt j e)^(-y) * Gamma y)
    · intro e he
      rw [← laplace hy (g e he)]
      exact intervalIntegral_tendsto_integral_Ioi _ (Mint hy (g e he)) tendsto_id
    exact ((tilt_limit j).cpow tendsto_const_nhds (side hj).2).mul_const _
  have b := Timed (f:=fun e r => ∫ x in (0:ℝ)..(-r), InIn.M y (tilt j e) x)
    (g:=fun _ => 0) (fun e he => lower_zero hy (g e he).le) tendsto_const_nhds
    (fun r hr => lower_limit hy (side hj).1 _ (neg_pos.mpr hr))
    (lower_zero hy (side hj).1.ge)
  have z := a.sub b
  rw [sub_zero] at z
  apply z.congr
  intro e he T r hT _ hr
  have u (x : ℝ) (hx : x<0) : IntervalIntegrable (InIn.M y (tilt j e)) volume 0 (-x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_pos.mpr hx).le).mpr
      ((Mint hy (g e he)).mono_set Ioc_subset_Ioi_self)
  have t := intervalIntegral.integral_add_adjacent_intervals (u r hr)
    ((u r hr).symm.trans (u T (hT.trans neg_one_lt_zero)))
  simp only [monomial]
  rw [←t, add_sub_cancel_left]

end Axis
end MWZ.Orders
