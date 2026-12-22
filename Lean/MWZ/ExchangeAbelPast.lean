module
public import MWZ.ExchangeAbel
/-! Fourier moments on the past half-axis. At most one excess power
of t may be absorbed by the undamped absolute-value estimate. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Window MWZ.External MWZ.Spectrum

def pw (n : ℕ) (z w : ℂ) (x : ℝ) :=
  (x:ℂ)^n * Bulk.power z x * exp (w*x)

def entry (n : ℕ) (z w : ℂ) (U : Wave) (x : ℝ) :=
  pw n z w x * U x / (x:ℂ)^4

def moment (n : ℕ) (z w : ℂ) (U : Wave) :=
  ∫ x in Iic (-1:ℝ), entry n z w U x

structure Growth (U : Wave) (r C : ℝ) : Prop where
  cont : Reg U
  pos : 0 ≤ C
  bound : ∀ x : ℝ, x≤ -1 → ‖U x‖ ≤ C * (-x)^r

variable {U : Wave} {r C x : ℝ} {z w : ℂ}

lemma neg (hx : x ≤ -1) : x < 0 := lt_of_le_of_lt hx neg_one_lt_zero

lemma cont_pw (n : ℕ) (z w : ℂ) : Reg (pw n z w) := by
  have c : Reg (Bulk.power z) :=
    fun _ h => (Bulk.power_deriv _ _ h).continuousAt.continuousWithinAt
  exact ((continuous_ofReal.pow _).continuousOn.mul c).mul
    (continuous_const.mul continuous_ofReal).cexp.continuousOn

lemma cont_entry (n : ℕ) (z w : ℂ) (h : Reg U) : Reg (entry n z w U) :=
  ((cont_pw n z w).mul h).div (continuous_ofReal.pow _).continuousOn
    fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)

lemma Growth.pw_bound (h : Growth U r C) (hx : x ≤ -1) (n m : ℕ) (z w : ℂ) :
    ‖pw n z w x * U x / (x:ℂ)^m‖ ≤
    C * ((-x)^(n+z.re+r-m) * Real.exp (w.re*x)) := by
  have l := neg_pos.mpr (neg hx)
  rw [norm_div,norm_mul,pw,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg (neg hx),Bulk.power,norm_cpow_eq_rpow_re_of_pos l,norm_exp,mul_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg (neg hx)]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.bound _ hx) (by positivity)) (by positivity)).trans_eq
  rw [Real.rpow_sub l,Real.rpow_add l,Real.rpow_add l,Real.rpow_natCast,Real.rpow_natCast]
  ring

lemma Growth.decay (h : Growth U r C) (n m : ℕ) (z : ℂ) (hw : 0<w.re) :
    Tendsto (fun x => pw n z w x * U x / (x:ℂ)^m) atBot (𝓝 0) := by
  have i := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (n+z.re+r-m) w.re hw).comp (tendsto_neg_atBot_atTop (G := ℝ))).const_mul C
  simp only [Function.comp_apply,neg_mul,mul_neg,neg_neg,mul_zero] at i
  exact squeeze_zero_norm' (Eventually.mono (eventually_le_atBot (-1:ℝ))
    fun _ hx => h.pw_bound hx n m z w) i

lemma Growth.integrable (h : Growth U r C) (n : ℕ) (z : ℂ) (hw : 0<w.re) :
    IntegrableOn (entry n z w U) (Iic (-1)) := by
  have c := (cont_entry n z w h.cont).mono (Iic_subset_Iio.mpr neg_one_lt_zero)
  have a : IntegrableAtFilter (fun x => Real.exp (w.re/2*x)) atBot volume :=
    ⟨Iic (-1),Iic_mem_atBot _,integrableOn_exp_mul_Iic (half_pos hw) _⟩
  apply (c.locallyIntegrableOn measurableSet_Iic).integrableOn_of_isBigO_atBot _ a
  apply Asymptotics.IsBigO.of_bound C
  have i := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (n+z.re+r-4) (w.re/2) (half_pos hw)).comp (tendsto_neg_atBot_atTop (G := ℝ)))
  simp only [Function.comp_def,neg_mul,mul_neg,neg_neg] at i
  filter_upwards [eventually_le_atBot (-1:ℝ),i.eventually (gt_mem_nhds zero_lt_one)] with x hx t
  apply (h.pw_bound hx n 4 z w).trans
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),show w.re*x=w.re/2*x+w.re/2*x by ring,
    Real.exp_add,← mul_assoc ((-x)^(_ : ℝ))]
  apply mul_le_mul_of_nonneg_left _ h.pos
  simpa using mul_le_mul_of_nonneg_right t.le (Real.exp_pos (w.re/2*x)).le
end MWZ.ExchangeAbel
