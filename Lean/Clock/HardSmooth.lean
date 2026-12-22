module
public import Clock.Regular
public import Clock.HardTailODE
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Energy differentiation of the measured SK moments. The endpoint
average is differentiated before either regulator is removed. -/
open Complex MeasureTheory Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m))

/-- Vary the hard frequency sum at fixed leg normalizations and fixed
mixed momentum. -/
def energy (j : ℕ) (x : ℝ) (c : Cutoffs) :=
  extract l p q L c (fun A => (A.atSum x).moment j)

theorem energy_finite_deriv (j : ℕ) (x : ℝ) (c : Cutoffs) :
    HasDerivAt (fun y => energy l p q L j y c) (-I * energy l p q L (j+1) x c) x := by
  have d := ((minus l p q L c).deriv_atSum j x).sub ((plus l p q L c).deriv_atSum j x)
  apply (d.const_mul (8*((p:ℂ)*q*r)^2)).congr_deriv
  simp only [energy,extract,LinearMap.coe_mk,AddHom.coe_mk]
  ring

private lemma sample_deriv (j : ℕ) (x a t : ℝ) :
    HasDerivAt (fun y => sampleAt (energy l p q L j y) a t)
      (-I * sampleAt (energy l p q L (j+1) x) a t) x := by
  by_cases h : 0 < a ∧ 0 < t
  · simp only [sampleAt,dite_eq_left h]
    exact energy_finite_deriv l p q L j x _
  · simp only [sampleAt,dite_eq_right h,mul_zero]
    exact hasDerivAt_const x 0

private lemma average_deriv (F : ℕ → ℝ → ℝ → ℂ) (j : ℕ) (e a x : ℝ)
    (hF : ∀ k, ContinuousOn (Function.uncurry (F k)) (univ ×ˢ uIcc a a⁻¹))
    (hd : ∀ y t, HasDerivAt (fun u => F j u t) (-I * F (j+1) y t) y) :
    HasDerivAt (fun u => average e a (F j u)) (-I * average e a (F (j+1) x)) x := by
  let f (k : ℕ) (y t : ℝ) := weightAt e t * F k y t
  have c (k : ℕ) : ContinuousOn (Function.uncurry (f k)) (univ ×ˢ uIcc a a⁻¹) :=
    ((show Continuous (weightAt e) by unfold weightAt;fun_prop).comp
      continuous_snd).continuousOn.mul (hF k)
  have i (k : ℕ) (y : ℝ) : IntervalIntegrable (f k y) volume a a⁻¹ :=
    ((c k).comp ((continuous_const (y := y)).prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ _,ht⟩)).intervalIntegrable
  let D := Icc (x-1) (x+1)
  have d : D ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc :
    IsCompact (D ×ˢ uIcc a a⁻¹)).exists_bound_of_continuousOn
      ((c (j+1)).mono (fun _ h => ⟨mem_univ _,h.2⟩))
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f j) (F' := fun y t => -I * f (j+1) y t) (bound := fun _ => C) d
    (Eventually.of_forall fun y => (i j y).aestronglyMeasurable_restrict_uIoc)
    (i j x)
    (((i (j+1) x).const_mul (-I)).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun t ht y hy => by
      simpa using hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ y _ => by
      apply ((hd y t).const_mul (weightAt e t)).congr_deriv
      unfold f
      ring)).2
  rw [intervalIntegral.integral_const_mul] at h
  apply (((hd x a⁻¹).const_mul (damping e a⁻¹)).add h).congr_deriv
  unfold InIn.average f
  ring

private lemma limit_deriv {F G : ℝ → ℝ → ℂ} {A B : ℝ → ℂ} {b x : ℝ}
    (hF : ∀ y ∈ Ioi b, Tendsto (fun t => F t y) (𝓝[>] 0) (𝓝 (A y)))
    (hG : TendstoLocallyUniformlyOn G B (𝓝[>] 0) (Ioi b))
    (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Ioi b, HasDerivAt (F t) (-I * G t y) y)
    (hx : b < x) : HasDerivAt A (-I * B x) x := by
  have hI : Isometry (fun z : ℂ => -I * z) := by
    apply Isometry.of_dist_eq
    intro z w
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul]
    simp
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi
    (hI.uniformContinuous.comp_tendstoLocallyUniformlyOn hG) hd hF hx

private lemma moving {b : ℝ} (hb : b < 0) (j : ℕ) (s : ℂ)
    {S : Wave} (cs : Bulk.Reg S) {G : ℝ → Wave}
    (cg : Continuous (fun t : ℝ × ℝ => G t.1 (min t.2 b))) :
    Continuous (fun t : ℝ × ℝ => ∫ y in min t.2 b..b,
      (-1/(y:ℂ))^4*S y*((s*y)^j * plane (t.1-q) s (extNorm p) y *
        plane q s (extNorm q) y * G t.2 y)) := by
  let f (t : ℝ × ℝ) (y : ℝ) := (-1/(y:ℂ))^4*S y*((s*y)^j *
    plane (t.1-q) s (extNorm p) y * plane q s (extNorm q) y * G t.2 y)
  have joint : Continuous (fun v : (ℝ × ℝ) × ℝ => f v.1 (min v.2 b)) := by
    have ct : Continuous (fun v : (ℝ × ℝ) × ℝ => min v.2 b) :=
      continuous_snd.min continuous_const
    have cz := continuous_ofReal.comp ct
    have hn (v : (ℝ × ℝ) × ℝ) : ((min v.2 b : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr ((min_le_right v.2 b).trans_lt hb).ne
    have c₁ := cs.comp_continuous ct (fun v => (min_le_right v.2 b).trans_lt hb)
    have c₂ : Continuous (fun v : (ℝ × ℝ) × ℝ => G v.1.2 (min v.2 b)) := cg.comp₂ (continuous_snd.comp continuous_fst) continuous_snd
    have c₃ : Continuous (fun v : (ℝ × ℝ) × ℝ =>
        (s*(min v.2 b:ℝ))^j * plane (v.1.1-q) s (extNorm p) (min v.2 b) *
         plane q s (extNorm q) (min v.2 b)) := by unfold plane; fun_prop
    exact (((continuous_const.div cz hn).pow 4).mul c₁).mul (c₃.mul c₂)
  have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := b) (f := fun x y => f x (min y b)) joint
    (continuous_snd.min (continuous_const (y := b)))
  apply c.neg.congr
  intro t
  rw [intervalIntegral.integral_symm b]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_ge (min_le_right t.2 b)] at hy
  exact congrArg (f t) (min_eq_left hy.2)

/-- Joint continuity in the probe energy and the averaged lower endpoint. -/
theorem sampled_continuous (j : ℕ) {a : ℝ} (ha : 0 < a) (hs : a < 1) :
    ContinuousOn (fun t : ℝ × ℝ => sampleAt (energy l p q L j t.1) a t.2)
      (univ ×ˢ uIcc a a⁻¹) := by
  have hb := neg_lt_zero.mpr ha
  have h := probe_kernel hb l p q L
  have cs := ((probe (-a) hb 0).window l m).cs
  have c : Continuous (fun t : ℝ × ℝ => energy l p q L j t.1 (probe (-a) hb t.2)) :=
    continuous_const.mul
      ((moving p q hb j 1 cs (G := fun x => (minus l p q L (probe (-a) hb x)).G.f) h.1).sub
       (moving p q hb j (-1) cs (G := fun x => (plus l p q L (probe (-a) hb x)).G.f) h.2))
  apply (c.comp (continuous_fst.prodMk continuous_snd.neg)).continuousOn.congr
  intro t ht
  have hat : a ≤ t.2 := by
    rw [uIcc_of_le (hs.trans ((one_lt_inv₀ ha).mpr hs)).le] at ht
    exact ht.2.1
  simp only [sampleAt,dite_eq_left (And.intro ha (ha.trans_le hat)),
    Function.comp_apply,probe,Pi.neg_apply,min_eq_left (neg_le_neg hat)]

/-- Differentiation includes the endpoint term in the Abel average. -/
theorem observation_deriv (j : ℕ) (e a x : ℝ) (ha : 0 < a) (hs : a < 1) :
    HasDerivAt (fun y => observation (energy l p q L j y) e a)
      (-I * observation (energy l p q L (j+1) x) e a) x :=
  average_deriv (fun k y => sampleAt (energy l p q L k y) a) j e a x
    (fun k => sampled_continuous l p q L k ha hs)
    (fun y t => sample_deriv l p q L j y a t)

/-- Differentiate the twice-regulated moment on the open energy range.
Only the next moment requires local uniform convergence. -/
theorem energy_deriv {b : ℝ} {A B : ℝ → ℝ → ℂ} {M₂ M₃ : ℝ → ℂ}
    (h₂ : ∀ e : ℝ, 0 < e → ∀ x ∈ Ioi b,
      Tendsto (fun a => observation (energy l p q L 2 x) e a) (𝓝[>] 0) (𝓝 (A e x)))
    (h₃ : ∀ e : ℝ, 0 < e → TendstoLocallyUniformlyOn
      (fun a x => observation (energy l p q L 3 x) e a) (B e) (𝓝[>] 0) (Ioi b))
    (k₂ : ∀ x ∈ Ioi b, Tendsto (fun e => A e x) (𝓝[>] 0) (𝓝 (M₂ x)))
    (k₃ : TendstoLocallyUniformlyOn B M₃ (𝓝[>] 0) (Ioi b))
    {x : ℝ} (hx : b < x) : HasDerivAt M₂ (-I * M₃ x) x := by
  refine limit_deriv (F := A) k₂ k₃ ?_ hx
  filter_upwards [self_mem_nhdsWithin] with e he y hy
  refine limit_deriv (F := fun a u => observation (energy l p q L 2 u) e a)
    (h₂ e he) (h₃ e he) ?_ hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs z _
  exact observation_deriv l p q L 2 e a z ha hs

end Clock.Bulk.SK
