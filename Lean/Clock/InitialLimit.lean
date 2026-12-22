module
public import Clock.Initial
public import Mathlib.MeasureTheory.Integral.Asymptotics
/-! Absolute convergence and limits of the initial SK coefficients.
No relation between the early and late cutoffs is required. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn
variable (l : ℝ) {r m s : ℝ} {u du : Wave}

private theorem past_int :
    IntegrableAtFilter (fun x : ℝ => (x^2)⁻¹) atBot volume := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr (integrableOn_Ioi_rpow_of_lt
      (show (-2:ℝ)< -1 by norm_num) (show (0:ℝ)<1 by norm_num))
  refine ⟨Iio (-1), Iio_mem_atBot _,?_⟩
  apply (h.mono_set (s := Iio (-1)) (fun x hx => by
    change 1 < -x
    linarith [mem_Iio.mp hx])).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change (-x)^(-2:ℝ) = _
  rw [Real.rpow_neg (by linarith [mem_Iio.mp hx]),Real.rpow_two,neg_sq]

private theorem future_int :
    IntegrableAtFilter (fun x : ℝ => (-x)^(-(1:ℝ)/2)) future volume := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (show (0:ℝ) ≤ 1 by norm_num)).mp (intervalIntegral.intervalIntegrable_rpow'
        (show (-1:ℝ)< -1/2 by norm_num)))
  refine ⟨Ioo (-1) 0, mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨-1,by simp,Subset.rfl⟩,?_⟩
  apply h.mono_set
  intro x hx
  exact ⟨neg_pos.mpr hx.2,by linarith [hx.1]⟩

theorem integrable (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    IntegrableOn (integrand l r u) (Iio 0) := by
  have h := integrand_cont l hu
  have he : StronglyMeasurableAtFilter (integrand l r u) future volume :=
    ⟨Iio 0,self_mem_nhdsWithin,h.aestronglyMeasurable measurableSet_Iio⟩
  obtain ⟨S,hS,hf⟩ := (future_estimate l hu hm).integrableAtFilter he future_int
  obtain ⟨x,hx,hxS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
  have k : IntegrableOn (integrand l r u) (Iic x) :=
    ((h.mono (Iic_subset_Iio.mpr hx)).locallyIntegrableOn measurableSet_Iic
      ).integrableOn_of_isBigO_atBot (past_estimate l bd) past_int
  apply (k.union hf).mono_set
  intro y hy
  exact (le_or_gt y x).imp id fun w => hxS ⟨w,hy⟩

def mass (l r : ℝ) (u : Wave) := ∫ x in Iio (0:ℝ), ‖integrand l r u x‖
def limit (l r : ℝ) (u : Wave) := ∫ x in Iio (0:ℝ), integrand l r u x

theorem bound (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {a b : ℝ} (ha : a < 0) (hb : b ≤ 0) :
    ‖C l r u a b‖ ≤ mass l r u := by
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply setIntegral_mono_set (integrable l hu bd hm).norm (.of_forall fun _ => norm_nonneg _)
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by rw [ae_iff]; simp] with x hx
  intro h
  exact lt_of_le_of_ne ((uIoc_subset_uIcc h).2.trans (max_le ha.le hb)) hx

theorem derivative (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {a b : ℝ} (ha : a < 0) (hb : b ≤ 0) :
    HasDerivAt (fun t => C l r u t b) (-integrand l r u a) a := by
  have h := integrand_cont l hu
  apply intervalIntegral.integral_hasDerivAt_left _
    (h.stronglyMeasurableAtFilter isOpen_Iio a ha) (h.continuousAt (Iio_mem_nhds ha))
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (min_le_max (a := a) (b := b))).mpr
    ((integrable l hu bd hm).mono_set (fun _ hx => hx.2.trans_le (max_le ha.le hb))) |>.mono_set
  rw [uIcc_of_le min_le_max]
  exact Subset.rfl

theorem initial_rate (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {b : ℝ} (hb : b ≤ 0) :
    deriv (fun t => C l r u t b) =O[atBot] (fun x : ℝ => (x^2)⁻¹) := by
  apply (past_estimate l bd).neg_left.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_lt_atBot 0] with a ha
  exact (derivative l hu bd hm ha hb).deriv.symm

variable {ι : Type} {f : Filter ι} [f.IsCountablyGenerated] {a b : ι → ℝ}

/-- In particular b may be identically zero. -/
theorem joint_limit (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    (ha : Tendsto a f atBot) (hb : Tendsto b f (𝓝[≤] (0:ℝ))) :
    Tendsto (fun i => C l r u (a i) (b i)) f (𝓝 (limit l r u)) := by
  let g := integrand l r u
  let H := fun i => (Ioc (a i) (b i)).indicator g
  have hi : Integrable g (volume.restrict (Iio (0:ℝ))) := integrable l hu bd hm
  have h : Tendsto (fun i => ∫ x in Iio (0:ℝ), H i x) f (𝓝 (limit l r u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (.of_forall fun _ => (hi.indicator measurableSet_Ioc).aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun x => norm_indicator_le_norm_self g x) hi.norm
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ha.eventually (eventually_lt_atBot x),
      hb.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (mem_Iio.mp hx)))] with i h₁ h₂
    exact (indicator_of_mem (show x ∈ Ioc (a i) (b i) from ⟨h₁,le_of_lt h₂⟩) g).symm
  apply h.congr'
  filter_upwards [ha.eventually (eventually_lt_atBot (-1)),hb.eventually
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))),
    hb.eventually self_mem_nhdsWithin] with i h₁ h₂ h₃
  unfold H
  rw [C,intervalIntegral.integral_of_le (le_of_lt (lt_trans h₁ h₂)),integral_indicator
    measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have eq : Ioc (a i) (b i) ∩ Iio 0 =ᵐ[volume] Ioc (a i) (b i) := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by rw [ae_iff];simp] with x hx
    exact ⟨fun h => h.1,fun h => ⟨h,lt_of_le_of_ne (h.2.trans h₃) hx⟩⟩
  rw [Measure.restrict_congr_set eq]

theorem future_limit (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {x : ℝ} (hx : x < 0) :
    Tendsto (C l r u x) future (𝓝 (C l r u x 0)) := by
  have h : IntervalIntegrable (integrand l r u) volume x 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mpr
      ((integrable l hu bd hm).mono_set (fun _ hy => hy.2))
  apply (intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc
    0 right_mem_uIcc).tendsto.mono_left
  rw [nhdsWithin_le_iff,uIcc_of_le hx.le]
  exact mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨x,hx,Ioo_subset_Icc_self⟩

theorem past_limit (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    Tendsto (fun T : ℝ => C l r u (-T) 0) atTop (𝓝 (limit l r u)) :=
  joint_limit l hu bd hm tendsto_neg_atTop_atBot (tendsto_const_nhdsWithin (by simp))

theorem time_deriv (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {T y : ℝ} (hT : 0 < T) (hy : y ≤ 0) :
    HasDerivAt (fun t => C l r u (-t) y) (integrand l r u (-T)) T := by
  apply ((derivative l hu bd hm (neg_lt_zero.mpr hT) hy).scomp T
    (hasDerivAt_id' T).neg).congr_deriv
  simp

theorem time_rate (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {y : ℝ} (hy : y ≤ 0) :
    deriv (fun t => C l r u (-t) y) =O[atTop] (fun T : ℝ => (T^2)⁻¹) := by
  apply ((past_estimate l bd).comp_tendsto tendsto_neg_atTop_atBot).congr'
  · filter_upwards [eventually_gt_atTop 0] with T hT using (time_deriv l hu bd hm hT hy).deriv.symm
  · exact .of_forall fun T => by simp

end Clock.Bulk.SK.Initial
