module
public import MWZ.OrdersOuter
/-! Uniform control at the small endpoint of the tilted soft
mixing integral. Its sign branches use the same half-plane limits. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Slit
open MWZ.Spectrum (pos0)
open Clock.BD Clock.BD.Schlafli
open MWZ.Orders.Sector (tilt_limit bound_M)
variable {k l m e P : ℝ} {j z : ℂ}

def edgeTerm (l m : ℝ) (z : ℂ) (x : ℝ) :=
  z^2 * InIn.M (BD.a l+2) z x * continuation m (z*x/2)

lemma rewrite_leg (l : ℝ) (hm : m≠0) (hz : 0<z.re) {x : ℝ} (hx : 0<x) :
    BD.Window.dot l m z x = edgeTerm l m z x := by
  have h : 0 < (z*x/2).re := by simpa using half_pos (mul_pos hz hx)
  rw [BD.Window.dot,Schlafli.integrand_eq m _ hz hx,kernel_eq m hm h,edgeTerm,InIn.M,
    show BD.a l+2-1=BD.a l-1+2 by ring,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),cpow_ofNat]
  ring

lemma factor_limit (m : ℝ) (hj : InIn.branch j) {x : ℝ} (hx : 0<x) :
    Tendsto (fun e => continuation m (tilt j e*x/2)) pos0 (𝓝 (continuation m (j*x/2))) := by
  have h : j*x/2 ∈ slitPlane := by
    have gi : j.im ≠ 0 := by rcases hj with rfl | rfl <;> simp
    apply mem_slitPlane_iff.mpr
    right
    simpa using div_ne_zero (mul_ne_zero gi hx.ne') (by norm_num : (2:ℝ)≠0)
  apply (continuation_cont m h).tendsto.comp (f:=fun e => tilt j e*x/2)
  refine tendsto_nhdsWithin_iff.mpr ⟨((tilt_limit j).mul_const _).div_const _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  have z : 0<(tilt j e).re := by simpa [tilt,(Axis.side hj).1] using mem_Ioi.mp he
  exact (show 0<(tilt j e*x/2).re by simpa using half_pos (mul_pos z hx)).le

lemma half_weight (m : ℝ) (hm : m≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, 0<z.re → ‖continuation m z‖ ≤ C := by
  obtain ⟨a,f⟩ := small_bound m
  obtain ⟨b,g⟩ := large_bound m hm
  refine ⟨max 0 (max a b),le_max_left _ _,fun z hz => le_trans ?_ (le_max_right _ _)⟩
  rcases le_total ‖z‖ 1 with u|u
  · exact (f z hz.le (ne_of_apply_ne re hz.ne') u).trans (le_max_left _ _)
  have k : 1≤Real.sqrt (2*‖z‖) := Real.one_le_sqrt.mpr (by linarith)
  exact (le_mul_of_one_le_left (norm_nonneg _) k).trans
    ((g z hz (by linarith)).trans (le_max_right _ _))

lemma on_edge (l : ℝ) (hm : m≠0) (hj : InIn.branch j) {b : ℝ} (hb : 0<b) :
    Tendsto (fun e => ∫ x in (0:ℝ)..b, BD.Window.dot l m (tilt j e) x) pos0
      (𝓝 (∫ x in (0:ℝ)..b, edgeTerm l m j x)) ∧
      IntervalIntegrable (edgeTerm l m j) volume 0 b := by
  obtain ⟨C,hC,c⟩ := half_weight m hm
  have w : -1 < (BD.a l+2).re-1 := by norm_num [BD.a,ix]
  let F (e x : ℝ) := BD.Window.dot l m (tilt j e) x
  have h : ∀ᶠ e in pos0, AEStronglyMeasurable (F e) (volume.restrict (Ioc 0 b)) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have hz : 0<(tilt j e).re := by simpa [tilt,(Axis.side hj).1] using mem_Ioi.mp he
    exact ((BD.Window.dot_integrable l m hz).mono_set Ioc_subset_Ioi_self).aestronglyMeasurable
  have p : ∀ᵐ x ∂volume.restrict (Ioc 0 b), Tendsto (fun e => F e x) pos0
      (𝓝 (edgeTerm l m j x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have t : Tendsto (fun e => InIn.M (BD.a l+2) (tilt j e) x) pos0 (𝓝 (InIn.M (BD.a l+2) j x)) :=
      tendsto_const_nhds.mul (((tilt_limit j).mul_const _).neg.cexp)
    apply ((((tilt_limit j).pow 2).mul t).mul (factor_limit m hj hx.1)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have hz : 0<(tilt j e).re := by simpa [tilt,(Axis.side hj).1] using mem_Ioi.mp he
    exact (rewrite_leg l hm hz hx.1).symm
  let R (x : ℝ) := 2^2*x^((BD.a l+2).re-1)*C
  have u : Integrable R (volume.restrict (Ioc 0 b)) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' w)).const_mul (2^2:ℝ)).mul_const C
  have t : ∀ᶠ e in pos0, ∀ᵐ x ∂volume.restrict (Ioc 0 b), ‖F e x‖ ≤ R x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    have hz : 0<(tilt j e).re := by simpa [tilt,(Axis.side hj).1] using he.1
    have hj' : ‖j‖=1 := by rcases hj with rfl|rfl <;> simp
    have z : ‖tilt j e‖ ≤ 2 := by
      apply (norm_add_le _ _).trans
      rw [hj',norm_real,Real.norm_eq_abs,abs_of_pos he.1];linarith [he.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold F R
    rw [rewrite_leg l hm hz hx.1,edgeTerm,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 2) (bound_M hz.le hx.1)
      (norm_nonneg _) (by norm_num)) (c _ (by simpa using half_pos (mul_pos hz hx.1)))
      (norm_nonneg _) (by have := hx.1;positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  simp only [intervalIntegral.integral_of_le hb.le]
  refine ⟨tendsto_integral_filter_of_dominated_convergence R h t u p, ?_⟩
  obtain ⟨s,hs⟩ := exists_seq_tendsto pos0
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hs.eventually (h.and t))
  let A (k : ℕ) := F (s (k+n))
  have z : ∀ᵐ x ∂volume.restrict (Ioc 0 b), Tendsto (fun k => A k x) atTop
      (𝓝 (edgeTerm l m j x)) := by
    filter_upwards [p] with x hx using hx.comp (hs.comp (tendsto_add_atTop_nat n))
  exact ⟨aestronglyMeasurable_of_tendsto_ae _ (fun k => (hn (k+n) (by omega)).1) z,
    hasFiniteIntegral_of_dominated_convergence u.hasFiniteIntegral (fun k => (hn (k+n) (by omega)).2) z⟩
end MWZ.Orders.Slit
