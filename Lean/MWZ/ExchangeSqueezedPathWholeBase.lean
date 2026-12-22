module
public import MWZ.ExchangeSqueezedPathMomentsPast

/-! Combine the low-frequency reference integral, the oscillatory
past, and the integrable last interval on the full negative half-line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.Window (Model)
open MWZ.External (Physical)
open Clock.Bulk.SoftRetarded

structure Whole (p : Model) (P : Bool → Wave) (a : Bool)
    (H : ℝ → Wave) (M : ℝ → ℝ → Wave) : Prop where
  error : Reads (fun q e => ∫ t in Iio (0:ℝ), M q e t * softError p.l p.m p.c (P a) q t) 0
  coeff : ∀ w, Reads (fun q e => (∫ t in Iio (0:ℝ), M q e t * Attach.wave p w t) -
    (∫ t in Iio (0:ℝ), H e t * Attach.wave p w t)) 0

variable {p : Model} {P : Bool → Wave} {a : Bool} {q : ℝ}
  {F : ℝ → Wave} {G J : Wave}

lemma glue (h : IntegrableOn (fun t => G t * J t) (Iio 0)) :
    tail G J + interval G J = ∫ t in Iio (0:ℝ), G t * J t := by
  have eq : Iic (-1:ℝ) ∪ Ioo (-1) 0 = Iio 0 := by
    ext t
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    constructor
    · rintro (h₁|h₂)
      · linarith
      exact h₂.2
    intro ht
    rcases le_or_gt t (-1) with h₁|h₂
    · exact Or.inl h₁
    exact Or.inr ⟨h₂, ht⟩
  rw [tail,interval,integral_Ioc_eq_integral_Ioo,← eq]
  exact (setIntegral_union (by exact disjoint_left.mpr (fun _ i j => not_lt_of_ge i j.1))
    measurableSet_Ioo (h.mono_set (Iic_subset_Iio.mpr neg_one_lt_zero))
    (h.mono_set Ioo_subset_Iio_self)).symm

lemma error_integrable (hp : Physical p P) (ha : p.α ≠ 0) (hq : 0<q)
    (h : ExchangeDirect.Measured p a p.m G) :
    IntegrableOn (fun t => G t * softError p.l p.m p.c (P a) q t) (Iio 0) := by
  apply ((h.1 q hq).sub (((h.2.1 p.m).const_mul (tone p.m q)).add
    ((h.2.1 (-p.m)).const_mul (tone (-p.m) q)))).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  simp only [Pi.sub_apply,Pi.add_apply,Triad.resolve hp ha rfl a ht hq,Attach.wave]
  ring

lemma gentle (hp : Physical p P) (a : Bool) :
    ∃ A : ℝ, 0≤A ∧ ∀ q : ℝ, 0<q → ∀ t : ℝ, t<0 →
      ‖softError p.l p.m p.c (P a) q t‖ ≤ A * ‖Bulk.power (3/2) t‖ := by
  obtain ⟨C,l⟩ := gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro k hk t ht
  rw [softError_eq _ _ _ _ hk ht,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((l _ (mul_neg_of_pos_of_neg hk ht)).trans
    (le_max_left _ _)) (norm_nonneg _)

lemma late_soft (hp : Physical p P) (a : Bool) (h : Tests F G) :
    Tendsto (fun q => interval (F q) (softError p.l p.m p.c (P a) q)) pos0 (𝓝 0) := by
  obtain ⟨B,b⟩ := h.envelope
  obtain ⟨A,hA,d⟩ := gentle hp a
  obtain ⟨_,c⟩ := soft_growth hp a
  simp only [interval,integral_Ioc_eq_integral_Ioo]
  conv => rhs;rw [← integral_zero (μ := volume.restrict late) (G:=ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((area.const_mul B).const_mul A) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (((h.regular q).mul (c.growth q hq).cont).mono
      Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [b,self_mem_nhdsWithin] with q h₁ hq using control h₁ hA (d q hq)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [mul_zero] using (h.point t ht).mul (c.zero t ht.2)

end MWZ.ExchangeLate
