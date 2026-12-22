module
public import MWZ.RayGrowth
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The normalized Cauchy data have a uniform bound for all positive momenta. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane Clock.BD.Schlafli

variable {m k t : ℝ}
def velocityRatio (k m t : ℝ) :=
  Bulk.logDeriv (dmode k m) t / ((1-k*t:ℝ):ℂ) / Bulk.power (3/2) t
lemma velocity_bound (hm : m≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, t < 0 → ‖velocityRatio 1 m t‖ ≤ C := by
  let H := vacuum zero_lt_one hm
  obtain ⟨X,h⟩ := eventually_atTop.1 ((past_bound _ H.velocity).and (eventually_ge_atTop 0))
  obtain ⟨C,c,j⟩ := (free_control H.free hm (time X)).2
  let M := ‖-ix 1 * incomingNorm 1‖+1
  refine ⟨C+M,add_nonneg c (by unfold M; positivity),fun t ht => ?_⟩
  have a := neg_pos.mpr ht
  have b : ‖Bulk.power (3/2) t‖ = Real.sqrt ((-t)^3) := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos a,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul a.le]
    norm_num
  have u : 0 < 1-t := by linarith
  have r : 1 ≤ 1-t := by linarith
  simp only [velocityRatio,one_mul,norm_div,b,norm_real,Real.norm_eq_abs,abs_of_pos u]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ u]
  rcases le_total (time X) t with e|e
  · have p := j t e ht
    exact p.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0≤M by unfold M;positivity))
      (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_right (by unfold M;positivity) r))
  have v : X ≤ Real.log (-t) := (Real.le_log_iff_exp_le a).mpr (by unfold time at e;linarith)
  obtain ⟨f,d⟩ := h (Real.log (-t)) v
  have l := Real.one_le_exp_iff.mpr d
  rw [Real.exp_log a] at l
  have y : ‖dmode 1 m t‖ ≤ M*(-t) := by
    simpa only [H,vacuum,time,Real.exp_log a,neg_neg] using f
  have i : -t ≤ Real.sqrt ((-t)^3) := by
    rw [Real.le_sqrt a.le (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (-t))]
  rw [Bulk.logDeriv,norm_mul,norm_real,Real.norm_eq_abs,abs_of_neg ht,mul_comm (-t)]
  exact mul_le_mul (y.trans (mul_le_mul (le_add_of_nonneg_left c) i a.le
    (by unfold M;positivity))) (by linarith) a.le (by unfold M; positivity)

lemma scaling (hk : 0<k) (ht : t<0) :
    velocityRatio k m t = velocityRatio 1 m (k*t) := by
  have n := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne') :
    ((↑(-t):ℂ) ≠ 0 ∨ (3/2:ℂ) = 0))
  have h := mul_neg_of_pos_of_neg hk ht
  have b : Bulk.power (3/2) (k*t) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr h).ne'))
  change Bulk.power (3/2) t ≠ 0 at n
  have j := ofReal_ne_zero.mpr hk.ne'
  have i := ofReal_ne_zero.mpr ht.ne
  have z := ofReal_ne_zero.mpr (sub_pos.mpr (h.trans zero_lt_one)).ne'
  simp only [velocityRatio,Bulk.logDeriv,dmode,neg_mul,one_mul,ofReal_one,ofReal_mul]
  field_simp

def radiusPower (x : ℝ) := Real.exp (3/2*x)
lemma radial (x : ℝ) : ‖Bulk.power (3/2) (time x)‖ = radiusPower x := by
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (negative _)),time,neg_neg,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,radiusPower]
  norm_num
  ring_nf

lemma real_both (hm : m≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ {k : ℝ}, 0<k → ∀ x : ℝ,
      ‖unitState (1+k*Real.exp x) (LogPlane.dataAt (BD.Schlafli.mode k m) (dmode k m) x)‖ ≤
      C * radiusPower x := by
  obtain ⟨A,a,f⟩ := global_bound hm
  obtain ⟨B,b,g⟩ := velocity_bound hm
  refine ⟨max A B,le_max_of_le_left a,fun {k} hk x => ?_⟩
  simp only [Prod.norm_def,unitState,LogPlane.dataAt]
  rw [max_mul_of_nonneg _ _ (show 0 ≤ radiusPower x from (Real.exp_pos _).le)]
  apply max_le_max
  · rw [BD.Schlafli.mode,norm_mul,radial,mul_comm]
    exact mul_le_mul_of_nonneg_right (f _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) (negative _))).1
      (Real.exp_pos _).le
  · have p := g _ (mul_neg_of_pos_of_neg hk (negative x))
    rw [← scaling hk (negative x),velocityRatio,norm_div,radial,
      div_le_iff₀ (show 0 < radiusPower x from Real.exp_pos _),Bulk.logDeriv] at p
    simpa only [time,mul_neg,sub_neg_eq_add] using p

end MWZ.Ray
