module
public import Clock.OrderedExchange
/-! A convergent expansion of the integrated A.12 kernel, including
equal energies. Offset 0 uses h itself. Offset 1 uses h/(1+h),
which is at most 1/2 on the entire sorted interval. -/
open Complex Set MeasureTheory Clock Clock.InIn Clock.InIn.Ordered
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central.Series

abbrev square := interval.prod interval
def unit := Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1

lemma support : ∀ᵐ x ∂square, x ∈ unit := by
  rw [square,interval,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

variable (w : ℝ) (n j k : ℕ) {h c : ℝ}

def profile (x : ℝ × ℝ) : ℂ :=
  (x.1:ℂ)^(s w+4+n) * (1-(x.2:ℂ))^k

def monomial (c : ℝ) (d : ℕ) (x : ℝ × ℝ) : ℂ :=
  profile w n k x * (↑(c-x.1*x.2):ℂ)^d

def coef (c : ℝ) (d : ℕ) :=
  ((d+j).choose j:ℂ) * ∫ x, monomial w n k c d x ∂square

lemma exponent : 0 < (s w+4+n).re := by
  norm_num [s,ix]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma prof_cont : Continuous (profile w n k) :=
  ((continuous_ofReal_cpow_const (exponent w n)).comp continuous_fst).mul
    ((continuous_const.sub (continuous_ofReal.comp continuous_snd)).pow _)

private lemma product_bound {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (h : y ≤ 1) :
    x*y ≤ 1 := (mul_le_of_le_one_left hy hx).trans h

lemma prof_bound {x : ℝ × ℝ} (hx : x ∈ unit) : ‖profile w n k x‖ ≤ 1 := by
  rw [profile,norm_mul,norm_pow,norm_cpow_eq_rpow_re_of_pos hx.1.1,
    ← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hx.2.2)]
  exact product_bound (Real.rpow_le_one hx.1.1.le hx.1.2 (exponent w n).le)
    (pow_nonneg (sub_nonneg.mpr hx.2.2) _)
    (pow_le_one₀ (sub_nonneg.mpr hx.2.2) (sub_le_self _ hx.2.1.le))

lemma offset (hc : c ∈ Icc (0:ℝ) 1) {x : ℝ × ℝ} (hx : x ∈ unit) :
    ‖(↑(c-x.1*x.2):ℂ)‖ ≤ 1 := by
  rw [norm_real,Real.norm_eq_abs,abs_le]
  have a := product_bound hx.1.2 hx.2.1.le hx.2.2
  have b := mul_nonneg hx.1.1.le hx.2.1.le
  constructor <;> linarith [hc.1,hc.2]

lemma mono_bound (hc : c ∈ Icc (0:ℝ) 1) (d : ℕ) {x : ℝ × ℝ} (hx : x ∈ unit) :
    ‖monomial w n k c d x‖ ≤ 1 := by
  rw [monomial,norm_mul,norm_pow]
  exact product_bound (prof_bound w n k hx) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (offset hc hx))

lemma mono_int (hc : c ∈ Icc (0:ℝ) 1) (d : ℕ) :
    Integrable (monomial w n k c d) square := by
  have g : Continuous (monomial w n k c d) :=
    (prof_cont w n k).mul ((continuous_ofReal.comp
      (continuous_const.sub (continuous_fst.mul continuous_snd))).pow d)
  exact (integrable_const (1:ℝ)).mono' g.aestronglyMeasurable
    (support.mono (fun _ hx => mono_bound w n k hc d hx))

def denom (c h : ℝ) := 1+c*h
def param (c h : ℝ) := h/denom c h

def term (c h : ℝ) (d : ℕ) (x : ℝ × ℝ) : ℂ :=
  (((d+j).choose j:ℂ) * (param c h:ℂ)^d) * monomial w n k c d x

lemma major (hc : c ∈ Icc (0:ℝ) 1) (hr : |param c h| < 1) :
    Summable fun d => ∫ x, ‖term w n j k c h d x‖ ∂square := by
  have z := (hasSum_choose_mul_geometric_of_norm_lt_one j
    (show ‖|param c h|‖ < 1 by simpa using hr)).summable
  apply Summable.of_nonneg_of_le (fun d => integral_nonneg fun _ => norm_nonneg _) _ z
  intro d
  let C := ((d+j).choose j:ℝ)*|param c h|^d
  have a : (∫ _ : ℝ × ℝ, C ∂square) = C := by
    rw [integral_prod _ (integrable_const C)]
    simp [interval,Measure.real]
  change _ ≤ C
  rw [← a]
  apply integral_mono_ae (((mono_int w n k hc d).const_mul _).norm)
    (integrable_const _)
  filter_upwards [support] with x hx
  change ‖term w n j k c h d x‖ ≤ C
  rw [term,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (mono_bound w n k hc d hx)

def kernel (h : ℝ) (x : ℝ × ℝ) : ℂ :=
  (x.1:ℂ)^(s w+4+n) * ratio j k (h*x.1) x.2

lemma kernel_int (hh : 0 ≤ h) : Integrable (kernel w n j k h) square := by
  let f := fun x : ℝ × ℝ => (↑(1+h*x.1*x.2):ℂ)^(j+1)
  have a : Continuous f := by unfold f; fun_prop
  have b : AEStronglyMeasurable (fun x => profile w n k x / f x) square :=
    ((prof_cont w n k).measurable.div a.measurable).aestronglyMeasurable
  have eq : kernel w n j k h = fun x => profile w n k x / f x := by
    ext x : 1
    rw [kernel,Ordered.ratio,profile,mul_div_assoc]
  rw [eq]
  apply (integrable_const (1:ℝ)).mono' b
  filter_upwards [support] with x hx
  have d := mul_nonneg (mul_nonneg hh hx.1.1.le) hx.2.1.le
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) ?_).trans (prof_bound w n k hx)
  dsimp only [f]
  rw [norm_pow,norm_real,Real.norm_of_nonneg (by linarith)]
  exact one_le_pow₀ (by linarith)

lemma point (hc : c ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (hr : |param c h| < 1)
    {x : ℝ × ℝ} (hx : x ∈ unit) :
    HasSum (fun d => term w n j k c h d x)
      ((denom c h:ℂ)^(j+1) * kernel w n j k h x) := by
  let r := (param c h:ℂ) * (↑(c-x.1*x.2):ℂ)
  have b : ‖r‖ < 1 := by
    rw [show r = _ from rfl,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (offset hc hx))
      (by simpa using hr)
  have he := (hasSum_choose_mul_geometric_of_norm_lt_one j b).mul_left (profile w n k x)
  have d : 0 < denom c h := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc.1 hh)
  have eq : 1 - r = (↑(1+h*x.1*x.2):ℂ) / (denom c h:ℂ) := by
    unfold r param
    push_cast
    field_simp [ofReal_ne_zero.mpr d.ne']
    unfold denom
    push_cast
    ring
  rw [eq,div_pow,div_div_eq_mul_div] at he
  convert he using 1
  · funext l
    unfold term monomial r
    rw [mul_pow]
    ring
  · rw [kernel,Ordered.ratio,profile]
    ring

theorem series (hc : c ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (hr : |param c h| < 1) :
    HasSum (fun d => coef w n j k c d * (param c h:ℂ)^d)
      ((denom c h:ℂ)^(j+1) * angular w n j k h) := by
  have aux (d : ℕ) : Integrable (term w n j k c h d) square :=
    (mono_int w n k hc d).const_mul _
  have e := hasSum_integral_of_summable_integral_norm aux (major w n j k hc hr)
  have r : (∫ x, ∑' d, term w n j k c h d x ∂square) =
      (denom c h:ℂ)^(j+1) * angular w n j k h := by
    trans ∫ x, (denom c h:ℂ)^(j+1) * kernel w n j k h x ∂square
    · apply integral_congr_ae
      filter_upwards [support] with x hx using (point w n j k hc hh hr hx).tsum_eq
    rw [integral_const_mul,integral_prod _ (kernel_int w n j k hh)]
    simp only [kernel,integral_const_mul,angular,interval]
  rw [r] at e
  convert e using 1
  funext d
  rw [coef,show (fun x => term w n j k c h d x) =
    (fun x => (((d+j).choose j:ℂ) * (param c h:ℂ)^d) * monomial w n k c d x) from rfl,
    integral_const_mul]
  ring

/-- Integer powers at every strict ordering, without truncation. -/
theorem open_interval (hh : 0 ≤ h) (hs : h < 1) :
    HasSum (fun d => coef w n j k 0 d * (h:ℂ)^d) (angular w n j k h) := by
  simpa [denom,param] using series w n j k (c := 0) (by simp) hh
    (by simpa [param,denom,abs_of_nonneg hh] using hs)

/-- Another chart including the tie h=1. This series has ratio
parameter h/(1+h) < 1 even at that point. -/
theorem closed_interval (hh : 0 ≤ h) :
    HasSum (fun d => coef w n j k 1 d * (↑(h/(1+h):ℝ):ℂ)^d / (↑(1+h:ℝ):ℂ)^(j+1))
      (angular w n j k h) := by
  have hd : 0 < 1+h := by linarith
  have hr : |param 1 h| < 1 := by
    simp only [param,denom,one_mul,abs_of_nonneg (div_nonneg hh hd.le)]
    exact (div_lt_one hd).mpr (by linarith)
  have e := (series w n j k (by simp) hh hr).div_const ((↑(1+h:ℝ):ℂ)^(j+1))
  simp only [denom,param,one_mul] at e
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hd.ne'))] at e
end MWZ.Central.Series
