module
public import MWZ.OrdersA

/-! For the ordered reference, beyond unit radial time the strip erased by
the final cutoff factors into a compact integral in v y and a tail in y.
The tail can be only conditionally summable at zero switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

lemma Econt (k : ℕ) : Continuous (Ordered.E k) := by
  let H : ℂ → ℝ → ℂ := fun z t => (1-(t:ℂ))^k * exp (z*t)
  have c : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have j : Continuous (fun z => ∫ t in (0:ℝ)..1, H z t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_const
  simp only [intervalIntegral.integral_of_le zero_le_one] at j
  exact j

variable {w : ℝ} {n j k : ℕ} {z θ : ℂ} {h b : ℝ}
lemma tilt_limit (θ : ℂ) : Tendsto (tilt θ) pos0 (𝓝 θ) := by
  simpa [tilt,pos0] using
    ((show Continuous (tilt θ) by unfold tilt;fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0)).tendsto

def leg (w : ℝ) (n k : ℕ) (z : ℂ) (h t : ℝ) :=
  (t:ℂ)^(s w+4+n) * Ordered.E k (-z*↑h*t)

lemma leg_small {t : ℝ} (w : ℝ) (n k : ℕ) (hz : 0≤z.re) (hh : 0<h)
    (ht : t ∈ Ioc (0:ℝ) 1) : ‖leg w n k z h t‖ ≤ 1 := by
  rw [leg,norm_mul,norm_cpow_eq_rpow_re_of_pos ht.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le ht.2 ?_)).trans (E_bound _ ?_)
  · norm_num [s,ix]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [mul_re,ofReal_im,ofReal_re,neg_re,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le) ht.1.le

def narrow (w : ℝ) (n k : ℕ) (z : ℂ) (h b : ℝ) :=
  ∫ t in Ioc (0:ℝ) (b/h), leg w n k z h t

lemma narrow_limit (w : ℝ) (n k : ℕ) (hθ : θ.re=0) (hh : 0<h) (hb : b<h) :
    Tendsto (fun e => narrow w n k (tilt θ e) h b) pos0 (𝓝 (narrow w n k θ h b)) := by
  have hu : b/h ≤ 1 := (div_le_one hh).mpr hb.le
  have c (a : ℂ) : ContinuousOn (leg w n k a h) (Ioc (0:ℝ) (b/h)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl ht.1))).mul ((Econt k).continuousAt.comp (f:=fun t:ℝ => -a*(h:ℂ)*t) (by fun_prop))
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun _ => (c _).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.mono (show ∀ᶠ e in pos0, 0<e from self_mem_nhdsWithin) fun _ he => (ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => leg_small w n k (by simpa [tilt,hθ] using (mem_Ioi.mp he).le)
        hh ⟨ht.1,ht.2.trans hu⟩)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (.of_forall fun t => tendsto_const_nhds.mul ((Econt k).continuousAt.tendsto.comp
      (((tilt_limit θ).neg.mul_const _).mul_const _)))

lemma narrow_zero (w : ℝ) (n k : ℕ) (hθ : θ.re=0) (hh : 0<h) :
    Tendsto (narrow w n k θ h) pos0 (𝓝 0) := by
  have t : Tendsto (fun b : ℝ => b/h) pos0 (𝓝 0) := by
    simpa using ((tendsto_id (x:=pos0)).mono_right nhdsWithin_le_nhds).div_const h
  refine squeeze_zero_norm' ?_ t
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hh)] with b hb hu
  have a : 0<b/h := div_pos hb hh
  have g : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 (b/h)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have r : (∫ _t in Ioc (0:ℝ) (b/h), (1:ℝ)) = b/h := by
    simp [Real.volume_real_Ioc,a.le]
  apply le_trans _ r.le
  exact norm_integral_le_of_norm_le g ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ ht => leg_small w n k hθ.ge hh ⟨ht.1,ht.2.trans ((div_le_one hh).mpr hu.le)⟩)

def outer (a z : ℂ) := ∫ y in Ioi (1:ℝ), InIn.M a z y
lemma bound_M {a : ℂ} (hz : 0≤z.re) {y : ℝ} (hy : 0<y) :
    ‖InIn.M a z y‖ ≤ y^(a.re-1) := by
  rw [InIn.M,norm_mul,norm_cpow_eq_rpow_re_of_pos hy,Complex.norm_exp]
  simp only [sub_re,one_re,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hy.le)))

lemma outer_limit {a θ : ℂ} (ha : a.re≠0) (hθ : θ.re=0) (hn : θ ≠ 0) :
    ∃ L, Tendsto (fun e => outer a (tilt θ e)) pos0 (𝓝 L) := by
  have pt (x : ℝ) : Tendsto (fun e => InIn.M a (tilt θ e) x) pos0 (𝓝 (InIn.M a θ x)) :=
    tendsto_const_nhds.mul (((tilt_limit θ).mul_const _).neg.cexp)
  have t {x : Set ℝ} (mx : MeasurableSet x) (sx : x ⊆ Ioi 0)
      (i : IntegrableOn (fun y : ℝ => y^(a.re-1)) x) :
      Tendsto (fun e => ∫ y in x, InIn.M a (tilt θ e) y) pos0 (𝓝 (∫ y in x, InIn.M a θ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ => ((Mcont _ _).mono sx).aestronglyMeasurable mx)
      ?_ i (.of_forall pt)
    filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem mx] with y hy
    exact bound_M (by simpa [tilt,hθ] using (mem_Ioi.mp he).le) (sx hy)
  rcases ha.lt_or_gt with l|l
  · exact ⟨_,t measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)⟩
  have h₁ := t measurableSet_Ioc Ioc_subset_Ioi_self
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  have sl : θ ∈ slitPlane := mem_slitPlane_iff.mpr (.inr fun h =>
    hn (Complex.ext hθ h))
  refine ⟨_,((((tilt_limit θ).cpow (tendsto_const_nhds (x:=-a)) sl).mul_const (Gamma a)).sub h₁).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  have hz : 0<(tilt θ e).re := by simpa [tilt,hθ] using mem_Ioi.mp he
  rw [← laplace l hz,ray,← Ioc_union_Ioi_eq_Ioi zero_le_one]
  have g := Mint l hz
  rw [setIntegral_union (show Disjoint (Ioc (0:ℝ) 1) (Ioi 1) from Set.disjoint_left.mpr (fun _ a b => not_lt.mpr a.2 b)) measurableSet_Ioi
    (g.mono_set Ioc_subset_Ioi_self) (g.mono_set (Ioi_subset_Ioi zero_le_one))]
  exact add_sub_cancel_left _ _

end MWZ.Orders.Sector
