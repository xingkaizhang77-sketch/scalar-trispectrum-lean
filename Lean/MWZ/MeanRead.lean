module
public import MWZ.MeanControl
import all Clock.OuterCutLimit
/-! Passage from a past limit to the particular Abel mean used on the two
time windows. The initial cutoff can approach the turning surface, so a
bound at zero is also needed. -/
open Complex Set Filter MeasureTheory Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
variable {F : Wave} {x : ℂ} {e : ℝ}

lemma cont (u : Safe F) (he : 0 < e) (d : ℝ) :
    ContinuousOn (fun t => weightAt d t * F (-(e*t))) (Ioi (0:ℝ)) := by
  refine ContinuousOn.mul (by unfold weightAt; fun_prop) (u.cont.comp (by fun_prop) ?_)
  exact fun _ ht => neg_lt_zero.mpr (mul_pos he ht)

def integral (F : Wave) (e : ℝ) := ∫ t in Ioi (0:ℝ), weightAt e t * F (-t)

lemma usable (u : Safe F) (h : Tendsto F atBot (𝓝 x)) (he : 0 < e) :
    IntegrableOn (fun t => weightAt e t * F (-t)) (Ioi (0:ℝ)) := by
  obtain ⟨C,_,hc⟩ := envelope u h
  have m := (cont u one_pos e).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  simp only [one_mul] at m
  refine (integrable (e^2*C) he).mono' m ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using basic ht e (hc _ ht)

lemma first (u : Safe F) (h : Tendsto F atBot (𝓝 x)) (he : 0 < e) :
    Tendsto (observation (fun w => F w.a) e) (𝓝[>] 0) (𝓝 (integral F e)) := by
  let g := fun t => weightAt e t * F (-t)
  have i := usable u h he
  have p (v r : ℝ) (hv : 0 ≤ v) (hr : v ≤ r) : IntervalIntegrable g volume v r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
      (i.mono_set fun _ h' => lt_of_le_of_lt hv h'.1)
  have s : Tendsto (fun a : ℝ => ∫ t in (0:ℝ)..a, g t) (𝓝[>] 0) (𝓝 0) := by
    have l := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
      (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := g)
      (measure_singleton 0) (by simpa using p 0 1 le_rfl zero_le_one)).tendsto
    rw [intervalIntegral.integral_same] at l
    exact l.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have r := (OuterCut.damp_zero he).mul (h.comp tendsto_neg_atTop_atBot)
  have j := (r.comp tendsto_inv_nhdsGT_zero).add
    ((intervalIntegral_tendsto_integral_Ioi 0 i tendsto_inv_nhdsGT_zero).sub s)
  rw [zero_mul,zero_add,sub_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds one_pos)] with a ha hs
  have pa := mem_Ioi.mp ha
  rw [observation,average_ext e a pa hs (G := fun t => F (-t))
    (fun t ht => by simp [sampleAt,pa,ht]),InIn.average]
  simp only [Function.comp_apply]
  have l : a ≤ a⁻¹ := hs.le.trans (one_le_inv₀ pa |>.mpr hs.le)
  change _ + ((∫ t in (0:ℝ)..a⁻¹, g t) - _) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (p _ _ le_rfl pa.le)
      (p _ _ pa.le l),add_sub_cancel_left]

lemma mass : (∫ t in Ioi (0:ℝ), weightAt 1 t) = 1 := by
  have g : IntegrableOn (fun t => weightAt 1 t * (1:ℂ)) (Ioi (0:ℝ)) :=
    usable (F := fun _ => 1) (stable continuousOn_const (IsBigO.of_bound 1 (Eventually.of_forall fun t => by simp))) tendsto_const_nhds one_pos
  simp only [mul_one] at g
  have s := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t => -weightAt 1 t)
    (a := 0) (fun t _ => damping_deriv 1 t) g.neg (OuterCut.damp_zero one_pos)
  simpa [integral_neg,damping] using s

lemma rescale (F : Wave) (he : 0 < e) :
    integral F e = ∫ t in Ioi (0:ℝ), weightAt 1 t * F (-(e⁻¹*t)) := by
  have c := integral_comp_mul_left_Ioi' (fun t => weightAt e t * F (-t)) 0 (inv_pos.mpr he)
  rw [mul_zero,← integral_smul] at c
  rw [integral,← c]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have ne := ofReal_ne_zero.mpr he.ne'
  simp only [weightAt,ofReal_mul,ofReal_one,ofReal_inv,real_smul]
  rw [show -(e:ℂ)*((e:ℂ)⁻¹*t) = -(1:ℂ)*t by field_simp]
  field_simp

lemma last (u : Safe F) (h : Tendsto F atBot (𝓝 x)) :
    Tendsto (integral F) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨C,hc,c⟩ := envelope u h
  have g : Tendsto (fun e : ℝ => ∫ t in Ioi (0:ℝ), weightAt 1 t * F (-(e⁻¹*t)))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), weightAt 1 t * x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound C 1) ?_ ?_ (integrable C one_pos) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (cont u (inv_pos.mpr he) 1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds one_pos)] with e he hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have p := mem_Ioi.mp ht
      have z := mem_Ioi.mp he
      have le := le_mul_of_one_le_left p.le ((one_le_inv₀ z).mpr hs.le)
      have m : major (e⁻¹*t) ≤ major t := Real.rpow_le_rpow_of_nonpos p le (by norm_num)
      simpa using basic p 1 ((c _ (p.trans_le le)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl m) hc))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (h.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero.atTop_mul_const (mem_Ioi.mp ht)))).const_mul _
  rw [integral_mul_const,mass,one_mul] at g
  exact g.congr' (eventually_mem_nhdsWithin.mono fun _ he => (rescale _ he).symm)

theorem Safe.read (u : Safe F) (h : Tendsto F atBot (𝓝 x)) : Reads (fun w => F w.a) x := by
  refine ⟨?_,integral F,fun e he => first u h he,last u h⟩
  intro e a he ha hs
  have m := MWZ.Mean.cont u one_pos e
  simp only [one_mul] at m
  refine IntervalIntegrable.congr ?_ ((m.mono (fun t ht => InIn.pos ha hs ht)).intervalIntegrable)
  intro t ht
  have ht' := InIn.pos ha hs (uIoc_subset_uIcc ht)
  simp [sampleAt,ha,ht']
end MWZ.Mean
