module
public import MWZ.ExchangeChargedQuadratic
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t : ℝ → ℝ} {i : ℝ → Vec} {d D : ℝ}
  {F U : ℝ → Wave}

def tailTo (F : ℝ → Wave) (q x : ℝ) := ∫ y in Ioc x 0, F q y

structure SafePiece (F : ℝ → Wave) : Prop where
  reg : ∀ q, Reg (F q)
  int : ∀ q x, x<0 → IntegrableOn (F q) (Ioc x 0)
  moves : ∀ x, x<0 → Tendsto (fun q => tailTo F q x) pos0 (𝓝 (tailTo F 0 x))
  bounded : ∃ C : ℝ, ∀ q x, x ∈ Ico (-1:ℝ) 0 → ‖tailTo F q x‖ ≤ C

lemma safePiece (f : Quadratic F) {M : ℝ} (hm : 0 ≤ M) (u : ∀ q, Reg (U q))
    (moves : ∀ x, x<0 → Tendsto (fun q => U q x) pos0 (𝓝 (U 0 x)))
    (bound : ∀ q x, x<0 → ‖U q x‖ ≤ M * (-x)^(3/2:ℝ)) :
    SafePiece (fun q => density (U q) (F q)) := by
  have reg (q) := factor_reg (u q) (f.reg q)
  have g (x : ℝ) (hx : x<0) : ∃ B : ℝ, 0≤B ∧
      ∀ q, ∀ y ∈ Ioo x 0, ‖density (U q) (F q) y‖ ≤ B * (-y)^(-1/2:ℝ) := by
    obtain ⟨C,c⟩ := f.estimate _ (neg_pos.mpr hx)
    rw [neg_neg] at c
    refine ⟨M*(max 0 C),by positivity,fun q y hy => ?_⟩
    have k := neg_pos.mpr hy.2
    rw [InIn.density,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hy.2]
    have v := (c q y hy).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg _))
    apply (div_le_div_of_nonneg_right (norm_mul_le_of_le (bound q y hy.2) v)
      (by positivity : 0≤(-y)^4)).trans
    have m : (-y)^(3/2:ℝ) * (-y)^2 / (-y)^4 = (-y)^(-1/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add k,← Real.rpow_sub k]
      norm_num
    rw [← m]
    exact le_of_eq (by ring)
  have e (x : ℝ) (hx : x<0) (B : ℝ) : IntegrableOn (fun y : ℝ => B * (-y)^(-1/2:ℝ)) (Ioo x 0) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp ((root_int x).const_mul _)
  have m (q x : ℝ) := ((reg q).mono (Ioo_subset_Iio_self (a:=x))).aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  refine ⟨reg,?_,?_,?_⟩
  · intro q x hx
    obtain ⟨B,_,w⟩ := g _ hx
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    apply (e _ hx B).mono' (m q x)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact w q y hy
  · intro x hx
    obtain ⟨B,_,w⟩ := g _ hx
    simp only [tailTo,integral_Ioc_eq_integral_Ioo]
    apply tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => B * (-y)^(-1/2:ℝ))
    · exact .of_forall fun q => m q x
    · exact .of_forall fun q => (ae_restrict_mem measurableSet_Ioo).mono (w q)
    · exact e x hx B
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact ((moves y hy.2).mul (f.moves y hy.2)).div_const _
  obtain ⟨B,hB,w⟩ := g _ neg_one_lt_zero
  refine ⟨∫ y in Ioo (-1:ℝ) 0, B * (-y)^(-1/2:ℝ),fun q x hx => ?_⟩
  rw [tailTo,integral_Ioc_eq_integral_Ioo]
  apply (norm_integral_le_of_norm_le (e _ hx.2 B) _).trans
  · apply setIntegral_mono_set (e _ neg_one_lt_zero B) _ (ae_of_all _ fun y (hy : y ∈ Ioo x 0) =>
      ⟨hx.1.trans_lt hy.1,hy.2⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg hB (Real.rpow_nonneg (neg_pos.mpr hy.2).le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact w q y ⟨hx.1.trans_lt hy.1,hy.2⟩

lemma SafePiece.regular (g : SafePiece F) (q : ℝ) : Reg (tailTo F q) := by
  apply (continuousOn_const (c := tailTo F q (-1)) |>.sub
    (regular_primitive (g.reg q))).congr
  intro x hx
  have d := (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)).mpr
    (g.int q _ neg_one_lt_zero)
  have h := (g.reg q).mono (negInterval neg_one_lt_zero hx)
  simp only [tailTo,Pi.sub_apply,← intervalIntegral.integral_of_le (mem_Iio.mp hx).le,
    ← intervalIntegral.integral_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)]
  exact (intervalIntegral.integral_interval_sub_left d h.intervalIntegrable).symm

lemma SafePiece.rewrite (g : SafePiece F) (q : ℝ) {x : ℝ} (hx : x<0) :
    (∫ y in (-1:ℝ)..x, F q y) = tailTo F q (-1) - tailTo F q x := by
  have d := (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)).mpr
    (g.int q _ neg_one_lt_zero)
  have h := (g.reg q).mono (negInterval neg_one_lt_zero hx)
  simp only [tailTo,← intervalIntegral.integral_of_le hx.le,
    ← intervalIntegral.integral_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)]
  rw [← intervalIntegral.integral_interval_sub_left d h.intervalIntegrable]
  ring

end MWZ.ExchangeCharged
