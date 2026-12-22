module
public import MWZ.MomentDirect
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

open MWZ.Window.Late
def shade (t : ℝ) := (Ico (-1:ℝ) 0).indicator (fun x => (-x)^((25:ℝ)/8)) t

lemma shade_int : Integrable shade Tilt.allTime := by
  rw [show shade = (Ico (-1:ℝ) 0).indicator
    (fun x => (-x)^((25:ℝ)/8)) from rfl]
  rw [integrable_indicator_iff measurableSet_Ico]
  unfold IntegrableOn Tilt.allTime
  rw [Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr (show Ico (-1:ℝ) 0 ⊆ Iio 0 from fun _ ht => ht.2),Tilt.line,
    restrict_withDensity measurableSet_Ico,integrable_withDensity_iff
      (by unfold Dyson.scale;fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have j : IntervalIntegrable (fun t : ℝ => (-t)^(-(7/8:ℝ))) MeasureTheory.volume (-1) 0 := by
    have k := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (by norm_num : -1 < -(7/8:ℝ))).comp_sub_left 0
    simpa only [zero_sub,neg_zero] using k
  apply ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (-1:ℝ)≤0)).mp j).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hp := neg_pos.mpr ht.2
  rw [ENNReal.toReal_ofReal (by positivity),show -(7/8:ℝ) = 25/8 - ↑(4:ℕ) by norm_num,
    Real.rpow_sub_natCast hp.ne',Dyson.scale]
  ring

def cover (x : Times 2) := ∏ j, shade (x j)

lemma cover_int : Integrable cover Rate.space :=
  Integrable.fintype_prod (μ := fun _ : Fin 2 => Tilt.allTime)
    (f := fun _ => shade) (fun _ => shade_int)

lemma cover_nonneg (x : Times 2) : 0≤ cover x := by
  apply Finset.prod_nonneg
  intro i _
  by_cases a : x i ∈ Ico (-1:ℝ) 0
  · rw [shade,indicator_of_mem a]
    exact Real.rpow_nonneg (neg_pos.mpr a.2).le _
  rw [shade,indicator_of_notMem a]

lemma cover_box {x : Times 2} {c : ℝ} (hx : ∀ i, x i ∈ Ico (-1:ℝ) 0) (g : c<x 0) :
    Window.Late.majorant 1 x ≤ |c|^((1:ℝ)/8)*cover x := by
  have a (i : Fin 2) : r 1 (x i)^13 = (-x i)^((1:ℝ)/8) * shade (x i) := by
    have h := neg_pos.mpr (hx i).2
    rw [r,div_one,shade,indicator_of_mem (hx i),← Real.rpow_mul_natCast h.le,
      ← Real.rpow_add h]
    norm_num
  have u := neg_pos.mpr (hx 0).2
  have v := neg_pos.mpr (hx 1).2
  have w : (-x 0)^((1:ℝ)/8) ≤ |c|^((1:ℝ)/8) := Real.rpow_le_rpow u.le
    ((neg_le_neg g.le).trans (neg_le_abs c)) (by norm_num)
  have l : (-x 1)^((1:ℝ)/8) ≤ 1 := Real.rpow_le_one v.le
    (by linarith [(hx 1).1]) (by norm_num)
  simp only [Window.Late.majorant,a,Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (cover_nonneg x)
  rw [Fin.prod_univ_two]
  exact (mul_le_of_le_one_right (by positivity) l).trans w

end MWZ.Moment

