module
public import MWZ.OrdersStrip
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

set_option maxHeartbeats 900000
variable {i k n : ℕ} {h b : ℝ} {z θ : ℂ}

lemma delta_meas (w : ℝ) (i j k : ℕ) (z : ℂ) (h : ℝ) :
    AEStronglyMeasurable (delta w i j k z h) planeMeasure := by
  rw [planeMeasure, Ordered.interval, Measure.prod_restrict]
  apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.prod measurableSet_Ioi)
  intro p hp
  have hp₁ := hp.1.1
  have hp₂ := hp.2
  have hc : ContinuousAt (fun x : ℝ × ℝ => (x.1:ℂ)^(s w-1)) p :=
    (continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl hp₁))
  have he := pow_ne_zero 4 (ofReal_ne_zero.mpr (mem_Ioi.mp hp₂).ne')
  apply ContinuousAt.continuousWithinAt
  unfold delta mono jet Ordered.poly Ordered.weight
  fun_prop (disch := first | exact he | exact mem_slitPlane_iff.mpr (.inl hp₁))

def dom (C : ℝ) (p : ℝ×ℝ) := (Ioc (0:ℝ) 1).indicator (fun _ => C) p.2

lemma int_dom (C : ℝ) : Integrable (dom C) planeMeasure := by
  have j : IntegrableOn (fun _ : ℝ => C) (Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  have t := (integrable_indicator_iff measurableSet_Ioc).mpr j
  exact (t.integrableOn (s:=Ioi 0)).comp_snd Ordered.interval

lemma delta_bound (w : ℝ) (j : ℕ) (b : ℝ) (hz : 0≤z.re)
    (hh : 0<h) (hi : i+k=n+4) {C : ℝ} (hc : ‖coeff n k z h‖ ≤ C) :
    ∀ᵐ p ∂planeMeasure, ‖(short h b).indicator (delta w i j k z h) p‖ ≤ dom C p := by
  filter_upwards [Central.support] with p hp
  have hv := hp.1.1
  have hy := mem_Ioi.mp hp.2
  by_cases a : p ∈ short h b
  · have ht : p.2 ∈ Ioc (0:ℝ) 1 := ⟨hy,a.2⟩
    rw [indicator_of_mem a,dom,indicator_of_mem ht,delta,
      pointwise_tail _ _ _ _ _ _ _ hv hy hi,norm_mul,norm_mul,
      norm_cpow_eq_rpow_re_of_pos hv,norm_mul (radial _ _ _)]
    have he : (-z*↑(h*p.1)*↑p.2).re ≤ 0 := by
      simp only [mul_re,ofReal_im,ofReal_re,neg_re,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hh.le hv.le)) hy.le
    have hn : ‖radial (n+j+1) z p.2‖ ≤ 1 := by
      rw [radial,norm_mul,Complex.norm_exp,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hy]
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hy.le ht.2)).trans
        (Real.exp_le_one_iff.mpr ?_)
      simp [mul_nonneg hz hy.le]
    have hn' := Real.rpow_le_one hv.le hp.1.2.le
      (show 0≤(s w+4+(n:ℂ)).re by norm_num [s,ix];linarith [Nat.cast_nonneg (α:=ℝ) n])
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn').trans hc)
    exact (mul_le_of_le_one_right (norm_nonneg _) (E_bound _ he)).trans hn
  rw [indicator_of_notMem a,norm_zero,dom]
  exact indicator_nonneg (fun _ _ => (norm_nonneg _).trans hc) _

def part (q : ℝ → ℝ → Set (ℝ×ℝ)) (w : ℝ) (i j k : ℕ) (h b : ℝ) (z : ℂ) :=
  ∫ p, (q h b).indicator (delta w i j k z h) p ∂planeMeasure

lemma compact (w : ℝ) (j : ℕ) (b : ℝ) (hθ : θ.re=0) (hh : 0<h) (hi : i+k=n+4) :
    Tendsto (fun e => part short w i j k h b (tilt θ e)) pos0
      (𝓝 (part short w i j k h b θ)) := by
  have t : Tendsto (fun e => ‖coeff n k (tilt θ e) h‖) pos0 (𝓝 ‖coeff n k θ h‖) :=
    ((show Continuous (fun z => coeff n k z h) by unfold coeff;fun_prop).continuousAt.tendsto.comp
      (tilt_limit θ)).norm
  have ht := t.eventually (gt_mem_nhds (lt_add_one _))
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (delta_meas _ _ _ _ _ _).indicator (mc _ _))
    ?_ (int_dom (‖coeff n k θ h‖+1)) ?_
  · filter_upwards [ht,self_mem_nhdsWithin] with e c he
    exact delta_bound w j b (by simpa [tilt,hθ] using (mem_Ioi.mp he).le) hh hi c.le
  filter_upwards with p
  by_cases a : p ∈ short h b
  · simp only [indicator_of_mem a]
    have g : Continuous (fun z => delta w i j k z h p) := by
      unfold delta mono jet Ordered.poly
      fun_prop
    exact g.continuousAt.tendsto.comp (tilt_limit θ)
  simp only [indicator_of_notMem a,tendsto_const_nhds]

lemma small (w : ℝ) (j : ℕ) (hθ : θ.re=0) (hh : 0<h) (hi : i+k=n+4) :
    Tendsto (fun b => part short w i j k h b θ) pos0 (𝓝 0) := by
  have e : (0:ℂ) = ∫ _p, (0:ℂ) ∂planeMeasure := by simp
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (delta_meas _ _ _ _ _ _).indicator (mc _ _))
    (.of_forall fun b => delta_bound w j b hθ.ge hh hi le_rfl) (int_dom _) ?_
  filter_upwards [Central.support] with p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
    (mul_pos (mul_pos hh hp.1.1) (mem_Ioi.mp hp.2)))] with b hb
  exact (indicator_of_notMem (show p ∉ short h b from fun a => not_le.mpr hb a.1) _).symm

end MWZ.Orders.Sector
