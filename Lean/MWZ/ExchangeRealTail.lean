module
public import MWZ.TiltGlobal
/-! A late strip on the common real time box. Near the origin the summed
kernel vanishes to order 13/4 per coordinate. Reserve one eighth of a power
of a coordinate in the strip. The remaining order 25/8 is integrable even
after multiplication by the fourth power of the scale factor. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Window.Late MWZ.Tilt
variable {n : ℕ} {x y t : ℝ}

def strong (t : ℝ) := min 1 ((-t)^((25:ℝ)/8))
def envelope (z : Times n) := ∏ i, strong (z i)

lemma late_int : Integrable (fun t : ℝ => (-t)^((25:ℝ)/8)) (entire 1) := by
  unfold entire
  rw [integrable_withDensity_iff (by unfold Dyson.scale;fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have j : IntervalIntegrable (fun t : ℝ => (-t)^(-(7/8:ℝ))) volume (-1) 0 := by
    have k := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (by norm_num : -1 < -(7/8:ℝ))).comp_sub_left 0
    simpa only [zero_sub,neg_zero] using k
  apply ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (-1:ℝ) ≤ 0)).mp j).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hp := neg_pos.mpr ht.2
  rw [ENNReal.toReal_ofReal (by positivity),show -(7/8:ℝ) = 25/8 - ↑(4:ℕ) by norm_num,
      Real.rpow_sub_natCast hp.ne',Dyson.scale]
  ring

lemma strong_pos (t : ℝ) (ht : t < 0) : 0 ≤ strong t :=
  le_min one_pos.le (Real.rpow_nonneg (neg_pos.mpr ht).le _)

lemma strong_int : Integrable strong allTime := by
  change IntegrableOn strong (Iio 0) Tilt.line
  have s : Iio (0:ℝ) = Iic (-1) ∪ Ico (-1) 0 := by
    ext t
    simp only [mem_Iio,mem_union,mem_Iic,mem_Ico]
    constructor
    · intro h
      rcases le_total t (-1) with h'|h'
      · exact .inl h'
      · exact .inr ⟨h',h⟩
    · rintro (h|h)
      · linarith
      · exact h.2
  have c : Continuous strong := by
    unfold strong
    fun_prop (disch := norm_num)
  rw [s,integrableOn_union]
  constructor
  · have t : Tilt.line.restrict (Iic (-1)) = Span.past (-1) :=
      restrict_withDensity measurableSet_Iic _
    have a := Span.total (show (-1:ℝ) < 0 by norm_num)
    unfold IntegrableOn
    rw [t]
    apply (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
    have h : ∀ᵐ u ∂Span.past (-1), u ∈ Iic (-1:ℝ) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Iic)
    filter_upwards [h] with u hu
    rw [Real.norm_of_nonneg (strong_pos u ((mem_Iic.mp hu).trans_lt (by norm_num)))]
    exact min_le_left _ _
  · have t : Tilt.line.restrict (Ico (-1) 0) = entire 1 :=
      restrict_withDensity measurableSet_Ico _
    unfold IntegrableOn
    rw [t]
    apply (late_int).mono' c.aestronglyMeasurable
    have h : ∀ᵐ u ∂entire 1, u ∈ Ico (-1:ℝ) 0 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
    filter_upwards [h] with u hu
    rw [Real.norm_of_nonneg (strong_pos u hu.2)]
    exact min_le_right _ _

lemma envelope_int : Integrable (@envelope n) (base allTime n) :=
  Integrable.fintype_prod (μ := fun _ : Fin n => allTime) (f := fun _ => strong) (fun _ => strong_int)

lemma cap_power (ht : t<0) : cap t = min 1 ((-t)^((26:ℝ)/8)) := by
  unfold cap r
  rw [div_one,← Real.rpow_mul_natCast (neg_pos.mpr ht).le]
  norm_num

lemma cap_le (ht : t<0) : cap t ≤ strong t := by
  rw [cap_power ht]
  rcases le_total (-t) 1 with h|h
  · exact min_le_min le_rfl (Real.rpow_le_rpow_of_exponent_ge
      (neg_pos.mpr ht) h (by norm_num))
  · exact le_min (min_le_left _ _) ((min_le_left _ _).trans
      (Real.one_le_rpow h (by norm_num)))

lemma cap_strip (ht : t<0) (hl : -x<t) (hx : x≤1) :
    cap t ≤ x^((1:ℝ)/8)*strong t := by
  have h : -t ≤ x := by linarith
  have hs := h.trans hx
  have a := neg_pos.mpr ht
  rw [cap_power ht,strong,min_eq_right (Real.rpow_le_one a.le hs (by norm_num : (0:ℝ)≤25/8))]
  apply (min_le_right _ _).trans
  rw [show (26:ℝ)/8 = 1/8 + 25/8 by norm_num,Real.rpow_add a]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow a.le h (by norm_num)) (by positivity)

lemma strip {z : Times n} (hz : Tilt.neg z) (i : Fin n) (hl : -x < z i) (hx : x≤1) :
    ‖Tilt.env z‖ ≤ x^((1:ℝ)/8)*‖envelope z‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ Tilt.env z from
    Finset.prod_nonneg fun j _ => cap_pos _ (hz j)),Real.norm_of_nonneg
      (show 0 ≤ envelope z from Finset.prod_nonneg fun j _ => strong_pos _ (hz j))]
  let f := fun j => if j = i then x^((1:ℝ)/8) else 1
  have b (j : Fin n) (_ : j ∈ Finset.univ) : cap (z j) ≤ f j * strong (z j) := by
    by_cases e : j=i
    · subst j
      simpa [f] using cap_strip (hz i) hl hx
    · simpa [f,e] using cap_le (hz j)
  refine (Finset.prod_le_prod₀ (fun j _ => cap_pos _ (hz j)) b).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  simp [f,envelope]

end MWZ.ExchangeReal
