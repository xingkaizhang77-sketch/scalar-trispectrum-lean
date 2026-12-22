module
public import MWZ.ExchangeSqueezedPathLateMotion

/-! Retain the full soft line at fixed positive momentum until the
early-time regulator has been removed on the late interval. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeDirect
open Clock.Bulk.SoftRetarded

def paired (p : Model) (v k t : ℝ) :=
  tone v k * Attach.wave p v t + tone (-v) k * Attach.wave p (-v) t

def interval (H J : Wave) := ∫ t in Ioc (-1:ℝ) 0, H t * J t

structure Admissible (H : Wave) : Prop where
  reg : Bulk.Reg H
  control : ∃ A : ℝ, 0≤A ∧ ∀ t : ℝ, t<0 → ‖H t‖ ≤ A * ‖Bulk.power (3/2) t‖

variable {p : Model} {P : Bool → Wave} {a : Bool} {v k q : ℝ}
  {F : ℝ → Wave} {G J : Wave}

lemma wave (p : Model) (v : ℝ) : Admissible (Attach.wave p v) := by
  refine ⟨continuousOn_const.mul (regPow _),‖Triad.factor p v‖,norm_nonneg _,?_⟩
  intro t ht
  rw [Attach.wave,norm_mul,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
    norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
  simp [Δ,ix]

lemma paired_reg (p : Model) (v k : ℝ) : Bulk.Reg (paired p v k) :=
  (continuousOn_const.mul (wave p v).reg).add (continuousOn_const.mul (wave p (-v)).reg)

lemma center (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool) (hk : 0<k) :
    Admissible (fun t => centered p a t k) := by
  obtain ⟨A,hA,d⟩ := center_uniform hp ha a
  refine ⟨?_,A,hA,fun t ht => d t ht k hk⟩
  have u : Bulk.Reg (fun t => gap p.l p.m p.c (P a) (k*t)) :=
    (gap_cont p.l p.m p.c (hp.growth a).1).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun _ ht => mul_neg_of_pos_of_neg hk ht)
  apply ((paired_reg p p.m k).add ((regPow (3/2)).mul u)).congr
  intro t ht
  simp only [Pi.add_apply,Pi.mul_apply]
  rw [resolve hp ha rfl a ht hk,softError_eq _ _ _ _ hk ht]
  rfl

lemma control {B : ℝ} (b : ∀ t ∈ late, ‖G t * Bulk.power (3/2) t‖ ≤ B * profile t)
    {A : ℝ} (hA : 0≤A) (d : ∀ t : ℝ, t<0 → ‖J t‖ ≤ A * ‖Bulk.power (3/2) t‖) :
    ∀ᵐ t ∂volume.restrict late, ‖G t * J t‖ ≤ A * (B * profile t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (d t ht.2) (norm_nonneg _)).trans
  rw [mul_left_comm,← norm_mul]
  exact mul_le_mul_of_nonneg_left (b t ht) hA

lemma vary (h : Tests F G) (j : Admissible J) :
    Tendsto (fun q => interval (F q) J) pos0 (𝓝 (interval G J)) := by
  obtain ⟨B,b⟩ := h.envelope
  obtain ⟨A,hA,d⟩ := j.control
  simp only [interval,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((area.const_mul B).const_mul A) ?_
  · filter_upwards with q
    exact (((h.regular q).mul j.reg).mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [b] with q hq using control hq hA d
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (h.point t ht).mul_const (J t)

theorem oscillations (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2) (a : Bool)
    (h : Tests F G) : Tendsto (fun q => interval (F q) (fun t => centered p a t q) -
      interval (F q) (paired p v q)) pos0 (𝓝 0) := by
  obtain ⟨B,b⟩ := h.envelope
  obtain ⟨A,hA,d⟩ := center_uniform hp ha a
  obtain ⟨C,l⟩ := gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  let diff := fun q t => centered p a t q - paired p v q t
  have r (q : ℝ) (hq : 0<q) : Bulk.Reg (diff q) :=
    (center hp ha a hq).reg.sub (paired_reg p v q)
  have eq (q t : ℝ) (hq : 0<q) (ht : t<0) :
      diff q t = softError p.l p.m p.c (P a) q t := by
    unfold diff
    rw [resolve hp ha hv a ht hq,paired,Attach.wave,Attach.wave,add_sub_cancel_left]
  have nc := le_max_right C 0
  have est (q : ℝ) (hq : 0<q) (t : ℝ) (ht : t<0) :
      ‖diff q t‖ ≤ max C 0 * ‖Bulk.power (3/2) t‖ := by
    rw [eq q t hq ht,softError_eq _ _ _ _ hq ht,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((l _ (mul_neg_of_pos_of_neg hq ht)).trans
      (le_max_left _ _)) (norm_nonneg _)
  have meas (q : ℝ) (hq : 0<q) :
      AEStronglyMeasurable (fun t => F q t * diff q t) (volume.restrict late) :=
    (((h.regular q).mul (r q hq)).mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  have dct : Tendsto (fun q => ∫ t in late, F q t * diff q t) pos0
      (𝓝 (∫ _ in late, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((area.const_mul B).const_mul (max C 0)) ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using meas q hq
    · filter_upwards [b,self_mem_nhdsWithin] with q g hq using control g nc (est q hq)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have z := (h.point t ht).mul (soft_limit p.l p.m p.c (hp.asymptote a) ht.2)
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [eq q t hq ht.2]
  rw [integral_zero] at dct
  apply dct.congr'
  filter_upwards [b,self_mem_nhdsWithin] with q g hq
  have u : IntegrableOn (fun t => F q t * centered p a t q) late :=
    ((area.const_mul B).const_mul A).mono'
      ((((h.regular q).mul (center hp ha a hq).reg).mono
        Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
      (control g hA (fun t ht => d t ht q hq))
  have z : IntegrableOn (fun t => F q t * diff q t) late :=
    ((area.const_mul B).const_mul (max C 0)).mono' (meas q hq) (control g nc (est q hq))
  have w : IntegrableOn (fun t => F q t * paired p v q t) late := by
    apply (u.sub z).congr
    exact .of_forall fun t => by simp only [Pi.sub_apply,diff]; ring
  simp only [interval,integral_Ioc_eq_integral_Ioo,diff,mul_sub]
  exact integral_sub u w

end MWZ.ExchangeLate
