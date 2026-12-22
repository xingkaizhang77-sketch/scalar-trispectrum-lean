module
public import Clock.BDModeVacuum
/-! The two closing arcs for rotation of the Schläfli contour. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

def radialLog (l m : ℝ) (w : ℂ) :=
  exp ((BD.a l+2)*w)*exp (-exp w)*continuation m (exp w/2)
def circular (l m x : ℝ) :=
  ∫ y : ℝ in (-(Real.pi/2))..0, radialLog l m (x+y*I)

lemma small_bound (m : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 → ‖continuation m z‖ ≤ C := by
  have r (y : ℝ) : ∃ c : ℝ, ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 →
      ‖z^(-ix y)*Gamma (ix y) + remainder y z‖ ≤ c := by
    have k := (isCompact_closedBall (0:ℂ) 1).inter_right
      (isClosed_le (continuous_const (y:=(0:ℝ))) continuous_re)
    obtain ⟨c,hc⟩ := k.exists_bound_of_continuousOn (f := remainder y)
      fun z _ => (cont_remainder y z).mono inter_subset_right
    refine ⟨Real.exp (Real.pi*|y|)*‖Gamma (ix y)‖ + c,?_⟩
    intro z hz n he
    apply (norm_add_le _ _).trans
    apply add_le_add _ (hc z ⟨by simpa using he,hz⟩)
    rw [norm_mul,cpow_def_of_ne_zero n,norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_le_exp]
    have t := mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨(neg_pi_lt_arg z).le,arg_le_pi z⟩) (abs_nonneg y)
    rw [← abs_mul] at t
    simpa [ix,log_im] using (le_abs_self (z.arg*y)).trans t
  obtain ⟨u,h⟩ := r m
  obtain ⟨v,j⟩ := r (-m)
  refine ⟨(u+v)/2,?_⟩
  intro z hz n he
  rw [continuation,add_add_add_comm,norm_div,norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (h z hz n he) (j z hz n he))) (by norm_num)

lemma large_bound (m : ℝ) (hm : m ≠ 0) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.re → 1/2 ≤ ‖z‖ →
      Real.sqrt (2*‖z‖) * ‖continuation m z‖ ≤ C := by
  refine ⟨2*Saddle.majorant m + Real.sqrt 2 * Real.sqrt Real.pi/2,?_⟩
  intro z hz he
  rw [← kernel_eq m hm hz]
  have hp : 0 < ‖z‖ := by linarith
  have t := Saddle.comparison m hz
  rw [norm_mul] at t
  have e : ‖exp (-z*2)‖ ≤ 1 := by
    rw [norm_exp,Real.exp_le_one_iff]
    norm_num [mul_re]
    linarith
  have g : ‖Saddle.g z‖ ≤ Real.sqrt Real.pi / Real.sqrt ‖z‖ / 2 := by
    rw [Saddle.g,norm_mul,norm_div,
      show (1/2:ℂ) = ↑(1/2:ℝ) by push_cast;rfl,
      norm_cpow_real,← Real.sqrt_eq_rpow,norm_div,norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Real.sqrt_div Real.pi_pos.le,norm_ofNat]
    exact mul_le_of_le_one_left (by positivity) e
  apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (Saddle.g z))
    (Real.sqrt_nonneg (2*‖z‖))).trans
  rw [mul_add]
  apply add_le_add
  · have l : Real.sqrt (2*‖z‖) ≤ 2*‖z‖ := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (by linarith)
  · apply (mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_mul (by norm_num)]
    have r := (Real.sqrt_pos.mpr hp).ne'
    exact le_of_eq (by field_simp)


private def arc := Ioc (-(Real.pi/2)) 0
private def rayAt (x y : ℝ) := exp ((x:ℂ)+y*I)/2

private lemma ray_norm (x y : ℝ) : ‖rayAt x y‖ = Real.exp x / 2 := by
  simp [rayAt,norm_exp]
private lemma arc_cos {y : ℝ} (hy : y ∈ arc) : 0 < Real.cos y :=
  Real.cos_pos_of_mem_Ioo ⟨hy.1,hy.2.trans_lt (half_pos Real.pi_pos)⟩

private lemma ray_pos (x : ℝ) {y : ℝ} (hy : y ∈ arc) : 0 < (rayAt x y).re := by
  simpa [rayAt,exp_re] using half_pos (mul_pos (Real.exp_pos x) (arc_cos hy))

private lemma angular (l m x : ℝ) (hm : m ≠ 0) :
    ContinuousOn (fun y : ℝ => radialLog l m (x+y*I)) arc := by
  have b : ContinuousOn (fun y : ℝ => continuation m (rayAt x y)) arc := by
    apply ContinuousOn.congr (f := fun y => kernel m (rayAt x y))
    · intro y hy
      exact ((equation m hm (ray_pos x hy)).1.continuousAt.comp
        (show ContinuousAt (rayAt x) y by unfold rayAt;fun_prop)).continuousWithinAt
    intro y hy
    exact (kernel_eq m hm (ray_pos x hy)).symm
  exact ContinuousOn.mul (by fun_prop) b

private lemma angular_bound (l m x y : ℝ) (hy : y ∈ arc) :
    ‖radialLog l m (x+y*I)‖ ≤ (Real.exp (Real.pi*|l|)) *
      Real.exp (-(Real.exp x*Real.cos y)) *
      (Real.sqrt (Real.exp x)* ‖continuation m (rayAt x y)‖) := by
  have h : l*y ≤ Real.pi*|l| := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨by linarith [hy.1,Real.pi_pos],hy.2.trans Real.pi_pos.le⟩) (abs_nonneg l)
  have v : ((BD.a l+2)*(x+y*I)).re = x/2 + l*y := by
    norm_num [BD.a,ix]
    ring
  rw [radialLog,norm_mul,norm_mul,norm_exp,norm_exp,v,Real.exp_add,Real.exp_half]
  simp only [neg_re,exp_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
    mul_zero,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add]
  calc
    _ ≤ (Real.sqrt (Real.exp x) * Real.exp (Real.pi * |l|)) *
      Real.exp (-(Real.exp x*Real.cos y)) * ‖continuation m (rayAt x y)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Real.sqrt_nonneg _)
    _ = _ := by ring


private lemma arcs_zero (l m : ℝ) (hm : m ≠ 0) (f : Filter ℝ) [f.IsCountablyGenerated]
    (C : ℝ) (w : ℝ → ℝ → ℝ)
    (hb : ∀ᶠ (x : ℝ) in f, ∀ y ∈ arc, ‖radialLog l m (x+y*I)‖ ≤ w x y ∧ w x y ≤ C)
    (ht : ∀ y ∈ arc, Tendsto (fun x => w x y) f (𝓝 0)) :
    Tendsto (circular l m) f (𝓝 0) := by
  have e : MeasurableSet arc := measurableSet_Ioc
  have j : -(Real.pi/2) ≤ 0 := by linarith [Real.pi_pos]
  unfold circular
  simp only [intervalIntegral.integral_of_le j]
  have p := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict arc)
    (F := fun x y : ℝ => radialLog l m (x+y*I)) (l := f) (f := fun _ => (0:ℂ))
    (fun _ => C) (.of_forall fun x => (angular l m x hm).aestronglyMeasurable e)
    (hb.mono (fun x hx => (ae_restrict_mem e).mono fun y hy =>
      (hx y hy).1.trans (hx y hy).2)) (integrableOn_const (by simp [arc]))
    ((ae_restrict_mem e).mono fun y hy =>
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hx =>
          (hx y hy).1) (ht y hy)))
  simpa [arc] using p

/-- The small-radius arc vanishes by the bounded late branches and the
large-radius arc by the uniform saddle estimate. The nondecaying endpoint
of the latter has measure zero. -/
theorem circular_vanish (l m : ℝ) (hm : m ≠ 0) :
    Tendsto (circular l m) atBot (𝓝 0) ∧ Tendsto (circular l m) atTop (𝓝 0) := by
  let N := Real.exp (Real.pi*|l|)
  have n : 0 < N := Real.exp_pos _
  have r (x y : ℝ) (hy : y ∈ arc) : Real.exp (-(Real.exp x*Real.cos y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos (Real.exp_pos x) (arc_cos hy)).le)
  constructor
  · obtain ⟨C,hc⟩ := small_bound m
    apply arcs_zero l m hm atBot (N*|C|) (fun x _ => N*(Real.sqrt (Real.exp x)*|C|))
    · filter_upwards [eventually_le_atBot 0] with x hx
      intro y hy
      have e := Real.exp_le_one_iff.mpr hx
      have b := hc _ (ray_pos x hy).le (ne_of_apply_ne re (ray_pos x hy).ne') (by rw [ray_norm];linarith)
      constructor
      · apply (angular_bound l m x y hy).trans
        exact mul_le_mul (mul_le_of_le_one_right n.le (r x y hy))
          (mul_le_mul_of_nonneg_left (b.trans (le_abs_self C)) (Real.sqrt_nonneg _))
          (by positivity) n.le
      · apply mul_le_mul_of_nonneg_left _ n.le
        exact mul_le_of_le_one_left (abs_nonneg C) (by simpa using Real.sqrt_le_sqrt e)
    intro y _
    simpa using (Real.tendsto_exp_atBot.sqrt.mul_const |C|).const_mul N
  · obtain ⟨C,hc⟩ := large_bound m hm
    apply arcs_zero l m hm atTop (N*|C|)
      (fun x y => N*Real.exp (-(Real.exp x*Real.cos y))*|C|)
    · filter_upwards [eventually_ge_atTop 0] with x hx
      intro y hy
      have b := hc _ (ray_pos x hy) (by rw [ray_norm];linarith [Real.one_le_exp_iff.mpr hx])
      rw [ray_norm,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
      constructor
      · exact (angular_bound l m x y hy).trans
          (mul_le_mul_of_nonneg_left (b.trans (le_abs_self C)) (by positivity))
      · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right n.le (r x y hy)) (abs_nonneg _)
    intro y hy
    have e := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.atTop_mul_const (arc_cos hy)))
    simpa [Function.comp_def] using (e.const_mul N).mul_const |C|

end Clock.BD.Schlafli
