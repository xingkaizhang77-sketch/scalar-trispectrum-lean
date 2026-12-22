module
public import MWZ.MeanRead
/-! Endpoint control at small initial time for a hard leg. -/
open Complex Set Filter MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Late SoftRetarded
variable {f u du F : Wave} {m k : ℝ}

lemma primitive (h : Bulk.Reg f) (i : ∀ a : ℝ, a < 0 → IntervalIntegrable f volume a 0) :
    Safe (fun a => ∫ t in a..0, f t) := by
  apply stable
  · exact fun x hx => (intervalIntegral.integral_hasDerivAt_left (i _ hx)
      (h.stronglyMeasurableAtFilter isOpen_Iio x hx)
      (h.continuousAt (Iio_mem_nhds hx))).continuousAt.continuousWithinAt
  have s := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
    (b₁ := -1) (b₂ := 0) (a := 0) (f := f) (μ := volume)
    (measure_singleton 0) (by norm_num;exact (i (-1) (by norm_num)))).tendsto
  have e := (s.mono_left (nhdsWithin_le_of_mem
    (Icc_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)))).neg
  exact (e.isBigO_one ℝ).congr_left fun x => (intervalIntegral.integral_symm _ _).symm

lemma third (h : Controlled (-1) f) (c : Bulk.Reg f) (l : ℝ) :
    Safe (fun x : ℝ => Bulk.power (ix l) x * f x / (x:ℂ)^3) := by
  refine ⟨((oscGood l).1.mul c).div (continuous_ofReal.continuousOn.pow 3)
    (fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)),?_⟩
  obtain ⟨C,_,b⟩ := h
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with x hx
  have t := neg_pos.mpr hx.2
  have r : Real.sqrt ((-x)^3)/(-x)^3 = major (-x) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul t.le,← Real.rpow_natCast (x := -x) (n := 3),
      ← Real.rpow_sub t]
    norm_num [major]
  rw [norm_div,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos t,
    show (ix l).re = 0 by simp [ix],Real.rpow_zero,one_mul,norm_pow,norm_real,
    Real.norm_of_nonpos hx.2.le,Real.norm_of_nonneg (show 0 ≤ major (-x) from Real.rpow_nonneg t.le _)]
  exact (div_le_div_of_nonneg_right (b x hx.1.le hx.2) (by positivity)).trans_eq
    (by rw [mul_div_assoc,r])

lemma edge (hu : Free k (Δ m) u du) (hm : m ≠ 0) (l : ℝ) (A N : ℂ) :
    Safe (bracket (particular k l m A N) u du) := by
  obtain ⟨h,d⟩ := free_control hu hm (-1)
  have f := third h (fun x hx => (hu.d _ hx).continuousAt.continuousWithinAt) l
  have v := third d (continuous_ofReal.continuousOn.mul
    (fun x hx => (hu.dd _ hx).continuousAt.continuousWithinAt)) l
  have eq : bracket (particular k l m A N) u du = fun x : ℝ =>
      (ix l * weight l m A N) * (Bulk.power (ix l) x * u x / (x:ℂ)^3) -
      weight l m A N * (Bulk.power (ix l) x * Bulk.logDeriv du x / (x:ℂ)^3) := by
    funext x
    simp only [bracket,particular,localTerm,Bulk.logDeriv]
    by_cases hx : (x:ℂ) = 0
    · simp [hx]
    field_simp
  rw [eq]
  exact (f.scale _).sub (v.scale _)

lemma coefficient (hu : Free k (Δ m) u du) (hm : m ≠ 0) (hf : Bulk.Reg F)
    {l : ℝ} {A N : ℂ} (hq : quad (F - forcing k l m A N)) :
    Safe (fun a => coeff (particular k l m A N) a 0 u du F) := by
  have h := hf.sub (forcing_reg k l m A N)
  exact (primitive (density_cont hu h) (fun _ ha => density_int hu hm h hq ha)).sub
    (edge hu hm l A N)
end MWZ.Mean
