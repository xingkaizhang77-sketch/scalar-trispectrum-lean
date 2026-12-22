module
public import Clock.Laplace

/-! The unrotated hard vertices in (3.11), (A.2) and (B.5).
z=ε+i or ε−i. The iε tilt acts on the exponential and on the legs.
The lower counterterm is fixed by the constant term of the leg polynomial. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def boundary (w : ℝ) (z : ℂ) (x : ℝ) :=
  (x:ℂ)^s w * (Complex.exp (-(z*x))*(1+z*x))
def basic (w : ℝ) (z : ℂ) (x : ℝ) := M (s w) z x * (1+z*x)

lemma Taylor (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖Complex.exp (-v)*(1+v)-1‖ ≤ 3*‖v‖^2 := by
  have he := norm_exp_sub_one_sub_id_le (x := -v) (by simpa)
  have hf := norm_exp_sub_one_le (x := -v) (by simpa)
  rw [norm_neg] at he hf
  rw [show Complex.exp (-v)*(1+v)-1 =
    (Complex.exp (-v)-1- -v)+(Complex.exp (-v)-1)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right hf (norm_nonneg v)]

lemma small (w : ℝ) (z : ℂ) :
    Tendsto (fun x : ℝ => boundary w z x - (x:ℂ)^s w) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun u : ℝ => u^((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)).tendsto
  have h := ht.mul_const (3*‖z‖^2)
  rw [zero_mul] at h
  have hn : Tendsto (fun x : ℝ => ‖z*(x:ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).const_mul z).norm.tendsto
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds one_pos)] with x hx hv
  have hp := mem_Ioi.mp hx
  unfold boundary
  rw [← mul_one ((x:ℂ)^s w),mul_assoc,one_mul,← mul_sub,norm_mul,norm_cpow_eq_rpow_re_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (Taylor _ (le_of_lt hv)) (Real.rpow_nonneg hp.le _)).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow,← mul_assoc 3,
    mul_left_comm,← Real.rpow_natCast (n := 2) (x := x),← Real.rpow_add hp]
  norm_num [s,ix,mul_comm]

lemma big (w : ℝ) {z : ℂ} (hz : 0 < z.re) : Tendsto (boundary w z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s w).re _ hz).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s w).re+1) _ hz).mul_const ‖z‖)
  rw [zero_mul,add_zero] at h
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold boundary
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (norm_nonneg _)) (norm_nonneg _)).trans
  rw [norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,
    norm_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hx,Real.rpow_add hx,Real.rpow_one]
  simp only [mul_zero,sub_zero,neg_mul]
  exact le_of_eq (by ring)

lemma boundary_deriv (w : ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary w z) (s w * basic w z x - z^2*M (s w+2) z x) x := by
  have h := (dreal x).const_mul z
  apply ((hasDerivAt_ofReal_cpow_const hx.ne' (s_ne w)).mul
    (h.neg.cexp.mul (h.const_add 1))).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [basic,M,Pi.neg_apply,Pi.mul_apply]
  rw [cpow_sub _ _ hn,cpow_one,show s w+2-1=s w+1 by ring,cpow_add _ _ hn,cpow_one]
  field_simp
  ring

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}
lemma time_limit {y z : ℂ} (hy : 0 < y.re) (hz : 0 < z.re) (ha : Tendsto a l (𝓝[>] 0))
    (hb : Tendsto b l atTop) :
    Tendsto (fun n => ∫ u in a n..b n, M y z u) l (𝓝 (z^(-y)*Gamma y)) := by
  have hi : IntegrableOn (M y z) (Ioi 0) := Mint hy hz
  have hbig := intervalIntegral_tendsto_integral_Ioi 0 hi hb
  have hsmall : Tendsto (fun r : ℝ => ∫ u in (0:ℝ)..r, M y z u) (𝓝[>] 0) (𝓝 0) := by
    have ii : IntervalIntegrable (M y z) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hi.mono_set Ioc_subset_Ioi_self)
    have h := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
      (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := M y z)
      (measure_singleton 0) (by simpa using ii)).tendsto
    rw [intervalIntegral.integral_same] at h
    exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have h := hbig.sub (hsmall.comp ha)
  rw [sub_zero] at h
  rw [← laplace hy hz]
  unfold ray
  apply h.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn an bn
  have h0 : 0 < a n := hn
  have h1 : a n ≤ b n := (le_of_lt an).trans bn
  have ii (v r : ℝ) (hv : 0 ≤ v) (hr : v ≤ r) :
      IntervalIntegrable (M y z) volume v r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
      (hi.mono_set fun _ h' => lt_of_le_of_lt hv h'.1)
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h0.le)
    (ii _ _ h0.le h1), add_sub_cancel_left]

def vertex (w : ℝ) (p : ℂ → ℂ) (z : ℂ) (x : ℝ) := M (s w) z x * p (z*x)
def fp (w : ℝ) (p : ℂ → ℂ) (z : ℂ) (a b : ℝ) :=
  (∫ x in a..b, vertex w p z x) + (a:ℂ)^s w / s w
def value (w : ℝ) (A B z : ℂ) :=
  z^(-s w)*Gamma (s w+2)*(1/s w + A + B*(s w+2))

lemma split_fp (w : ℝ) (p : ℂ → ℂ) (A B z : ℂ)
    (hp : ∀ t, p t = 1+t+A*t^2+B*t^3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    fp w p z a b =
    (boundary w z b - (boundary w z a - (a:ℂ)^s w) +
      z^2*(∫ x in a..b, M (s w+2) z x))/s w
    + A*z^2*(∫ x in a..b, M (s w+2) z x) + B*z^3*(∫ x in a..b, M (s w+2+1) z x) := by
  have pos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx : x ∈ Icc a b).1)
  have im (y : ℂ) : IntervalIntegrable (M y z) volume a b :=
    ((Mcont y z).mono (fun _ hx => pos _ hx)).intervalIntegrable
  have ib : IntervalIntegrable (basic w z) volume a b :=
    (((Mcont (s w) z).mono (fun _ hx => pos _ hx)).mul
      (show Continuous (fun x : ℝ => 1+z*x) by fun_prop).continuousOn).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => boundary_deriv w z (pos x hx)) ((ib.const_mul _).sub ((im _).const_mul _))
  rw [intervalIntegral.integral_sub (ib.const_mul _) ((im _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  have g : ∀ x ∈ uIcc a b, vertex w p z x = basic w z x + A*z^2*M (s w+2) z x +
      B*z^3*M (s w+2+1) z x := by
    intro x hx
    have h := pos x hx
    rw [vertex,hp,basic,succM _ _ _ h,show s w+2=s w+1+1 by ring,
      succM _ _ _ h,succM _ _ _ h]
    ring
  unfold fp
  rw [intervalIntegral.integral_congr g, intervalIntegral.integral_add
    (ib.add ((im _).const_mul _)) ((im _).const_mul _),
    intervalIntegral.integral_add ib ((im _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linear_combination (norm := skip) e / s w
  field_simp [s_ne w]
  ring

lemma real_time (w : ℝ) (p : ℂ → ℂ) (A B : ℂ) (hp : ∀ t, p t = 1+t+A*t^2+B*t^3)
    {z : ℂ} (hz : 0 < z.re) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => fp w p z (a n) (b n)) l (𝓝 (value w A B z)) := by
  have h : 0 < (s w+2).re := by norm_num [s,ix]
  have hn := ne_of_apply_ne Complex.re (by simpa using hz.ne' : z.re ≠ (0:ℂ).re)
  have m := time_limit h hz ha hb
  have n := time_limit (y := s w+2+1) (by simp; linarith [show (s w).re = -3/2 by norm_num [s,ix]]) hz ha hb
  have g := ((((big w hz).comp hb).sub ((small w z).comp ha)).add
    (m.const_mul (z^2))).div_const (s w)
  have t := (g.add (m.const_mul (A*z^2))).add (n.const_mul (B*z^3))
  have u : z^(-(s w+2)) = z^(-s w)/z^2 := by rw [neg_add,← sub_eq_add_neg,cpow_sub _ _ hn,cpow_ofNat]
  have v : z^(-(s w+2+1)) = z^(-s w)/z^3 := by
    rw [show -(s w+2+1) = -s w-3 by ring,cpow_sub _ _ hn,cpow_ofNat]
  rw [u,v,Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using h.ne'))] at t
  convert t.congr' (f₂ := fun n => fp w p z (a n) (b n)) ?_ using 2
  · unfold value
    field_simp
    ring
  · filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
      with j hj aj bj using (split_fp w p A B z hp hj ((le_of_lt aj).trans bj)).symm
end Clock.InIn
