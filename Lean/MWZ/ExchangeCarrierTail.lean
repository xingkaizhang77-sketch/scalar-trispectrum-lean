module
public import MWZ.ExchangeCarrier
public import MWZ.ExchangeAbelGeneral
/-! The inverse-time remainder is integrable after multiplication by
the hard current and either the physical soft error or a signed power.
A single envelope works down to vanishing real switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
variable {p : Model} {P : Bool → Wave} {R : ℝ → Wave} {C : ℝ}

def fromCurrent (X : ℝ → Wave) : Weight :=
  fun q e t => InIn.damping e (-t) * X q t / (t:ℂ)^2

structure Residue (R : ℝ → Wave) (C : ℝ) : Prop where
  regular : ∀ q, Reg (R q)
  small : ∀ q t : ℝ, t≤ -1 → ‖R q t‖*(-t) ≤ C
  point : ∀ t : ℝ, t≤ -1 → Tendsto (fun q => R q t) pos0 (𝓝 (R 0 t))

lemma current_reg {X : ℝ → Wave} {q e : ℝ} (h : Reg (X q)) :
    Reg (fromCurrent X q e) := by
  have a : Continuous (fun t => InIn.damping e (-t)) := by unfold InIn.damping;fun_prop
  exact (a.continuousOn.mul h).div (continuous_ofReal.pow _).continuousOn
    (fun _ hy => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))

lemma current_bound {U : Wave} {A t e q : ℝ} (he : 0≤e) (ht : t≤ -1)
    (h : Residue R C) (g : ‖U t‖ ≤ A * ‖Bulk.power (3/2) t‖) (ha : 0≤A) :
    ‖fromCurrent R q e t * U t‖ ≤ A * (C * (-t)^(-(3/2:ℝ))) := by
  have j := ExchangeAbel.neg ht
  have b := neg_pos.mpr j
  have f : ‖InIn.damping e (-t) * R q t‖ ≤ C/(-t) :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Span.contraction he b.le)).trans ((le_div_iff₀ b).2 (h.small _ _ ht)))
  rw [fromCurrent,norm_mul]
  apply (mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans
  rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg j,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right f (sq_nonneg _))
    (norm_nonneg _)).trans_eq
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos b,show (3/2:ℂ).re = 3/2 by norm_num,
      show -(3/2:ℝ) = 3/2 - (3:ℕ) by norm_num,Real.rpow_sub b,Real.rpow_natCast]
  ring

lemma residue_integral {q e : ℝ} {U : Wave} (h : Residue R C) (he : 0≤e) (u : Admissible U) :
    IntegrableOn (fun t => fromCurrent R q e t * U t) (Iic (-1)) := by
  obtain ⟨A,l,g⟩ := u.control
  apply (((power_tail (by norm_num : -(3/2:ℝ)< -1)).const_mul C).const_mul A).mono'
  · exact (((current_reg (h.regular q)).mul u.reg).mono
      (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
    current_bound he ht h (g t (ExchangeAbel.neg ht)) l

lemma residue_far {U : ℝ → Wave} {V : Wave} {A : ℝ} (h : Residue R C)
    (u : ∀ q : ℝ, 0<q → Reg (U q)) (ha : 0≤A)
    (g : ∀ q : ℝ, 0<q → ∀ t : ℝ, t<0 → ‖U q t‖ ≤ A * ‖Bulk.power (3/2) t‖)
    (j : ∀ t : ℝ, t<0 → Tendsto (fun q => U q t) pos0 (𝓝 (V t))) :
    Far (fromCurrent R) U (tail (fromCurrent R 0 0) V) := by
  have b := ((power_tail (by norm_num : -(3/2:ℝ)< -1)).const_mul C).const_mul A
  have m (q : ℝ) (hq : 0<q) (e : ℝ) :
      AEStronglyMeasurable (fun t => fromCurrent R q e t * U q t) (volume.restrict (Iic (-1))) :=
    (((current_reg (h.regular q)).mul (u q hq)).mono
      (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic
  refine ⟨fun _ _ hq he => residue_integral h he.le ⟨u _ hq,A,ha,g _ hq⟩,
    fun q => tail (fromCurrent R q 0) (U q),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall (m q hq)) ?_ b ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
        current_bound (mem_Ioi.mp he).le ht h (g _ hq _ (ExchangeAbel.neg ht)) ha
    filter_upwards with t
    exact (((dampMoves (E:=fun e => e) nhdsWithin_le_nhds t).mul_const
      (R q t)).div_const ((t:ℂ)^2)).mul_const (U q t)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ b ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using m _ hq 0
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
      current_bound le_rfl ht h (g _ hq _ (ExchangeAbel.neg ht)) ha
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
    (((h.point t ht).const_mul (InIn.damping 0 (-t))).div_const ((t:ℂ)^2)).mul
      (j t (ExchangeAbel.neg ht))

theorem residue_control (hp : Physical p P) (a : Bool) (h : Residue R C) :
    Controlled p P a (fromCurrent R) (fun w => tail (fromCurrent R 0 0) (Attach.wave p w)) := by
  obtain ⟨_,m⟩ := soft_growth hp a
  obtain ⟨A,b,g⟩ := gentle hp a
  refine ⟨?_,?_,fun _ _ he => residue_integral h he.le ⟨regPow _,1,zero_le_one,
    fun _ _ => by rw [one_mul]⟩⟩
  · have d := residue_far (V:=fun _ => 0) h (fun q hq => (m.growth q hq).cont) b g
      (fun t ht => m.zero t ht)
    simpa only [tail,mul_zero,integral_zero,gapAt] using d
  intro w
  obtain ⟨_,l,s⟩ := (ExchangeLate.wave p w).control
  exact residue_far h (fun _ _ => (ExchangeLate.wave p w).reg) l (fun _ _ => s)
    (fun _ _ => tendsto_const_nhds)
end MWZ.ExchangeCarrier
