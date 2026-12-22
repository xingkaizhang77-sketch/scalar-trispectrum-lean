module
public import Clock.UniformFutureEstimate
/-! Vanishing of the future endpoint under the same past-cutoff average
as the hard mixed insertion, uniformly in the external energy sum. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private def damp (e x : ℝ) := Real.exp (-e*x)*(1+e*x)
private def wt (e x : ℝ) := e^2*x*Real.exp (-e*x)

private lemma norm_damp {e x : ℝ} (he : 0 < e) (hx : 0 < x) :
    ‖damping e x‖ = damp e x := by
  rw [show damping e x = (damp e x:ℂ) by simp [damping,damp]]
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold damp; positivity)]

private lemma norm_wt {e x : ℝ} (he : 0 < e) (hx : 0 < x) :
    ‖weightAt e x‖ = wt e x := by
  rw [show weightAt e x = (wt e x:ℂ) by simp [weightAt,wt]]
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold wt; positivity)]

lemma average_bound {e a K : ℝ} (he : 0 < e) (ha : 0 < a) (hs : a < 1) (hk : 0 ≤ K)
    {F : Wave} (h : ∀ t ∈ uIcc a a⁻¹, ‖F t‖ ≤ K) :
    ‖InIn.average e a F‖ ≤ K := by
  have i : IntervalIntegrable (wt e) volume a a⁻¹ :=
    (show Continuous (wt e) by unfold wt; fun_prop).intervalIntegrable _ _
  have v : (∫ t in a..a⁻¹, wt e t) = damp e a - damp e a⁻¹ := by
    rw [show damp e a - damp e a⁻¹ = -damp e a⁻¹ - -damp e a by ring]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -damp e t) _ i
    intro t _
    apply ((((hasDerivAt_id' t).const_mul (-e)).exp.mul
      (((hasDerivAt_id' t).const_mul e).const_add 1)).neg).congr_deriv
    unfold wt
    ring
  have ha' := hs.trans ((one_lt_inv₀ ha).mpr hs)
  have w : (∫ t in a..a⁻¹, wt e t*K) = (damp e a - damp e a⁻¹)*K := by
    rw [intervalIntegral.integral_mul_const,v]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have sub : ‖∫ t in a..a⁻¹, weightAt e t * F t‖ ≤ ∫ t in a..a⁻¹, wt e t*K := by
    apply intervalIntegral.norm_integral_le_of_norm_le ha'.le (.of_forall ?_) (i.mul_const K)
    intro t ht
    have ht' : t ∈ uIcc a a⁻¹ := by rw [uIcc_of_le ha'.le];exact ⟨ht.1.le,ht.2⟩
    have hp := pos ha hs ht'
    rw [norm_mul,norm_wt he hp]
    exact mul_le_mul_of_nonneg_left (h t ht') (by unfold wt; positivity)
  apply (add_le_add (mul_le_mul_of_nonneg_left (h _ right_mem_uIcc) (norm_nonneg _)) sub).trans
  rw [w,norm_damp he (inv_pos.mpr ha),← add_mul,add_sub_cancel]
  apply mul_le_of_le_one_left hk
  unfold damp
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
  exact Real.add_one_le_exp _

theorem upper_zero_uniform (l p q : ℝ) {r m : ℝ} (V : Vacuum r m)
    (hm : m ≠ 0) (e : ℝ) (he : 0 < e) :
    TendstoUniformlyOn (fun a x => observation (upperSurface l p q V.kernel x) e a)
      (fun _ => 0) (𝓝[>] 0) (Icc r (p+q)) := by
  obtain ⟨K,hK,h⟩ := upper_bound l p q V hm
  have hv : Tendsto (fun a : ℝ => K*‖power (Δ m) (-a)/↑(-a:ℝ)‖) (𝓝[>] 0) (𝓝 0) := by
    have hn : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) future := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with a ha using neg_lt_zero.mpr ha
    simpa using ((power_small m).comp hn).norm.const_mul K
  have hw : Tendsto (fun a : ℝ => (p+q)*|-a|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun a : ℝ => (p+q)*|-a|) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    hw.eventually (gt_mem_nhds one_pos),hv.eventually (gt_mem_nhds hε)] with a ha hs h2 h3 x hx
  have pa := mem_Ioi.mp ha
  have la := mem_Iio.mp hs
  rw [dist_zero_left]
  apply lt_of_le_of_lt _ h3
  apply average_bound he pa la (by positivity)
  intro t ht
  have pt := pos pa la ht
  have ha' : a ≤ t := by
    rw [uIcc_of_le (la.trans ((one_lt_inv₀ pa).mpr la)).le] at ht
    exact ht.1
  rw [sampleAt,dite_eq_left ⟨pa,pt⟩]
  exact h _ (neg_le_neg ha') (neg_le_neg la.le) (le_of_lt h2) x hx

end Clock.Bulk.SK
