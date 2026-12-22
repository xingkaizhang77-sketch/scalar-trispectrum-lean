module
public import Clock.InIn
/-! A.12. In the ordered triangle write h=1/R and x=h v y.
After removing the external phase, subtract a finite Taylor expansion
in the first time. This isolates a regular radial integral without
making any subtraction of a nonintegral power of h. -/
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

def E (k : ℕ) (w : ℂ) := ∫ t in Ioc (0:ℝ) 1, (1-(t:ℂ))^k * exp (w*t)

private lemma step (k : ℕ) (w : ℂ) :
    ((k:ℂ)+1)*E k w = 1+w*E (k+1) w := by
  let F : Wave := fun t => (1-(t:ℂ))^(k+1)*exp (w*t)
  let f (j : ℕ) : Wave := fun t => (1-(t:ℂ))^j * exp (w*t)
  have d (x : ℝ) (_ : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F
      (w*f (k+1) x-((k:ℂ)+1)*f k x) x := by
    apply ((((dreal x).const_sub 1).pow (k+1)).mul ((dreal x).const_mul w).cexp).congr_deriv
    simp only [f,Nat.add_sub_cancel,Pi.pow_apply]
    push_cast
    ring
  have hi (j : ℕ) : IntervalIntegrable (f j) volume 0 1 :=
    (show Continuous (f j) by unfold f; fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((hi (k+1)).const_mul w).sub ((hi k).const_mul ((k:ℂ)+1)))
  rw [intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one] at h
  simp only [F, ofReal_one,sub_self,zero_pow (Nat.succ_ne_zero k),zero_mul, ofReal_zero,
    sub_zero,one_pow,mul_zero,Complex.exp_zero,one_mul,zero_sub] at h
  change ((k:ℂ)+1)*(∫ t in Ioc (0:ℝ) 1, f k t) = 1+w*(∫ t in Ioc (0:ℝ) 1, f (k+1) t)
  linear_combination -h

def poly (k : ℕ) (w : ℂ) := ∑ i ∈ Finset.range (k+1), w^i/i.factorial

lemma remainder (k : ℕ) (w : ℂ) :
    exp w = poly k w + w^(k+1)/k.factorial*E k w := by
  induction k with
  | zero =>
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => exp (w*t)) (f' := fun t : ℝ => w*exp (w*t))
      (a := 0) (b := 1)
      (fun t _ => by apply ((dreal t).const_mul w).cexp.congr_deriv; ring)
      ((show Continuous (fun t : ℝ => w*exp (w*t)) by fun_prop).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one] at e
    simp only [ofReal_zero,mul_zero,Complex.exp_zero,ofReal_one,mul_one] at e
    simp [poly,E,e]
  | succ k ih =>
    have a : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have b : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [ih, show poly (k+1) w = poly k w + w^(k+1)/(k+1).factorial by
      unfold poly;rw [Finset.sum_range_succ],Nat.factorial_succ]
    push_cast
    rw [show E k w = (1+w*E (k+1) w)/((k:ℂ)+1) from
      (eq_div_iff a).mpr ((mul_comm _ _).trans (step k w))]
    field_simp
    ring

/-- After subtraction, all radial exponents are natural numbers. -/
def radial (j : ℕ) (z : ℂ) (y : ℝ) := (y:ℂ)^j * exp (-(z*y))

lemma radial_eq (j : ℕ) (z : ℂ) : radial j z = M ((j:ℂ)+1) z := by
  ext y : 1
  simp [radial,M]

theorem radial_integral (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ y in Ioi (0:ℝ), radial j z y) = (j.factorial:ℂ)/z^(j+1) := by
  rw [radial_eq]
  have h := laplace (a := (j:ℂ)+1) (by simp; positivity) hz
  rw [Gamma_nat_eq_factorial, cpow_neg, ← Nat.cast_add_one,cpow_natCast] at h
  rw [show (j:ℂ)+1=↑(j+1:ℕ) by simp]
  exact h.trans (by ring)

def interval : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsFiniteMeasure interval := by unfold interval; infer_instance

def tilted (j k : ℕ) (z : ℂ) (r y t : ℝ) :=
  (1-(t:ℂ))^k * radial j (z*↑(1+r*t)) y

lemma tilted_int (j k : ℕ) {z : ℂ} {r : ℝ} (hz : 0 < z.re) (hr : 0 ≤ r) :
    Integrable (Function.uncurry (tilted j k z r)) ((volume.restrict (Ioi 0)).prod interval) := by
  have hg : IntegrableOn (radial j z) (Ioi 0) := by
    rw [radial_eq]; exact Mint (by simp; positivity) hz
  apply (hg.norm.comp_fst interval).mono'
  · exact (show Continuous (Function.uncurry (tilted j k z r)) by
      unfold Function.uncurry tilted radial; fun_prop).aestronglyMeasurable
  unfold interval
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  obtain ⟨hy,ht⟩ := hp
  have h1 : ‖1-(p.2:ℂ)‖ ≤ 1 := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  simp only [Function.uncurry,tilted,radial,norm_mul,norm_pow]
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) h1)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp]
  simp
  nlinarith [mul_nonneg (mul_nonneg hz.le (mul_nonneg hr ht.1.le)) (mem_Ioi.mp hy).le]

def ratio (j k : ℕ) (r t : ℝ) := (1-(t:ℂ))^k / (↑(1+r*t):ℂ)^(j+1)

theorem radial_tail (j k : ℕ) {z : ℂ} {r : ℝ} (hz : 0 < z.re) (hr : 0 ≤ r) :
    (∫ y in Ioi (0:ℝ), radial j z y * E k (-z*r*y)) =
      ((j.factorial:ℂ)/z^(j+1)) * ∫ t, ratio j k r t ∂interval := by
  have e (y : ℝ) : radial j z y * E k (-z*r*y) = ∫ t, tilted j k z r y t ∂interval := by
    rw [E,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    simp only [tilted,radial,ofReal_add,ofReal_one,ofReal_mul]
    rw [show -(z*(1+↑r*↑t)*↑y) = -(z*↑y)+ -z*↑r*↑y*↑t by ring,exp_add]
    ring
  simp_rw [e]
  rw [integral_integral_swap (tilted_int j k hz hr),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  have ht0 := ht.1
  have hp : 0 < (z*↑(1+r*t)).re := by simp; positivity
  unfold tilted ratio
  rw [integral_const_mul,radial_integral _ hp,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring


/-- Dimensionless coefficient after the radial integral. The Abel
parameter no longer occurs in this integral. -/
def angular (w : ℝ) (n j k : ℕ) (h : ℝ) :=
  ∫ v in Ioc (0:ℝ) 1, (v:ℂ)^(s w + 4 + n) * ∫ t, ratio j k (h*v) t ∂interval

lemma angular_bound (w : ℝ) (n j k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖angular w n j k h‖ ≤ 1 := by
  have eq : (∫ _v in Ioc (0:ℝ) 1, (1:ℝ)) = 1 := by simp [Real.volume_real_Ioc]
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) interval := integrable_const _
  unfold angular
  refine (norm_integral_le_of_norm_le hi ?_).trans eq.le
  filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with v hv
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hv.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hv.1.le hv.2
    (by norm_num [s,ix]; linarith [Nat.cast_nonneg (α := ℝ) n]))).trans
  refine (norm_integral_le_of_norm_le hi ?_).trans eq.le
  filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  have a : 0 ≤ h*v*t := mul_nonneg (mul_nonneg hh hv.1.le) ht.1.le
  rw [ratio,norm_div,norm_pow,norm_pow,← ofReal_one,← ofReal_sub,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg (by linarith : 0 ≤ 1+h*v*t)]
  exact div_le_one_of_le₀ ((pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])).trans
    (one_le_pow₀ (by linarith))) (by positivity)

end Clock.InIn.Ordered
