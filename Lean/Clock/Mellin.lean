module
public import Clock.Base

/-! The continued BD vertex on the decaying ray x = -i a u.
The finite part subtracts just the divergent endpoint power: the linear
Taylor coefficient of exp(-u)(1+u+A u²+B u³) vanishes. -/
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock

def moment (z : ℂ) (u : ℝ) := (Real.exp (-u):ℂ) * (u:ℂ)^(z-1)
def base (w u : ℝ) := moment (s w) u * (1 + u)
def edge (w u : ℝ) := (u:ℂ)^s w * ((Real.exp (-u) : ℂ) * (1 + u))
def kernel (w : ℝ) (A B : ℂ) : Wave := fun u =>
  base w u + A * moment (s w+2) u + B * moment (s w+2+1) u

/-- Unphased finite part. Lower and upper cutoffs are independent. -/
def cutoff (w : ℝ) (A B : ℂ) (a b : ℝ) :=
  (∫ u in a..b, kernel w A B u) + (a:ℂ)^s w / s w

lemma moment_cont (z : ℂ) {u : ℝ} (hu : 0 < u) : ContinuousAt (moment z) u := by
  apply ContinuousAt.mul (by fun_prop)
  exact continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl hu))

lemma edge_deriv (w : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (edge w) (s w * base w u - moment (s w+2) u) u := by
  have hd := ((hasDerivAt_id' u).neg.exp).ofReal_comp
  apply ((hasDerivAt_ofReal_cpow_const hu.ne' (s_ne w)).mul
    (hd.mul ((dreal u).const_add 1))).congr_deriv
  have h := ofReal_ne_zero.mpr hu.ne'
  simp only [base, moment, Pi.neg_apply, Pi.mul_apply, ofReal_mul, ofReal_neg, ofReal_one]
  rw [cpow_sub _ _ h, cpow_one, show s w+2-1 = s w+1 by ring,
    cpow_add _ _ h, cpow_one]
  field_simp
  ring

lemma edge_zero (w : ℝ) :
    Tendsto (fun u : ℝ => edge w u - (u:ℂ)^s w) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun u : ℝ => u^((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)).tendsto
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  have h₁ : Real.exp (-u)*(1+u) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
    exact Real.add_one_le_exp u
  have h₂ : |Real.exp (-u)*(1+u)-1| ≤ u^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (by linarith : 0 ≤ 1+u)]
  unfold edge
  rw [← mul_one ((u:ℂ)^s w)] -- normalize the endpoint subtraction
  simp only [mul_assoc, one_mul, ← mul_sub, norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
  have eq : (Real.exp (-u):ℂ)*(1+u)-1 = ↑(Real.exp (-u)*(1+u)-1) := by push_cast; rfl
  rw [eq, norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hp.le _)).trans
  rw [← Real.rpow_natCast (n := 2), ← Real.rpow_add hp]
  norm_num [s, ix]

lemma edge_infty (w : ℝ) : Tendsto (edge w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht (r : ℝ) : Tendsto (fun u => u^r * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 one_pos
  have h := (ht (s w).re).add (ht ((s w).re + 1))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [edge, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_add hu, Real.rpow_one]
  rw [show 1+(u:ℂ) = ↑(1+u:ℝ) by simp, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  ring

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}

lemma moment_limit {z : ℂ} (hz : 0 < z.re) (ha : Tendsto a l (𝓝[>] 0))
    (hb : Tendsto b l atTop) :
    Tendsto (fun n => ∫ u in a n..b n, moment z u) l (𝓝 (Gamma z)) := by
  have hi : IntegrableOn (moment z) (Ioi 0) := GammaIntegral_convergent hz
  have hbig := intervalIntegral_tendsto_integral_Ioi 0 hi hb
  have hsmall : Tendsto (fun r : ℝ => ∫ u in (0:ℝ)..r, moment z u) (𝓝[>] 0) (𝓝 0) := by
    have ii : IntervalIntegrable (moment z) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hi.mono_set Ioc_subset_Ioi_self)
    have h := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
      (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := moment z)
      (measure_singleton 0) (by simpa using ii)).tendsto
    rw [intervalIntegral.integral_same] at h
    exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have h := hbig.sub (hsmall.comp ha)
  rw [sub_zero] at h
  rw [Gamma_eq_integral hz]
  apply h.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn an bn
  have h0 : 0 < a n := hn
  have h1 : a n ≤ b n := (le_of_lt an).trans bn
  have ii (v r : ℝ) (hv : 0 ≤ v) (hr : v ≤ r) :
      IntervalIntegrable (moment z) volume v r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
      (hi.mono_set fun _ h' => lt_of_le_of_lt hv h'.1)
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h0.le)
    (ii _ _ h0.le h1), add_sub_cancel_left]

lemma cutoff_eq (w : ℝ) (A B : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cutoff w A B a b =
    (edge w b - (edge w a - (a:ℂ)^s w) + ∫ u in a..b, moment (s w+2) u) / s w
     + A * (∫ u in a..b, moment (s w+2) u)
     + B * (∫ u in a..b, moment (s w+2+1) u) := by
  have hpos (u : ℝ) (hu : u ∈ uIcc a b) : 0 < u :=
    lt_of_lt_of_le ha ((uIcc_of_le hab ▸ hu : u ∈ Icc a b).1)
  have im (z : ℂ) : IntervalIntegrable (moment z) volume a b :=
    ContinuousOn.intervalIntegrable fun u hu => (moment_cont z (hpos u hu)).continuousWithinAt
  have ib : IntervalIntegrable (base w) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    exact ((moment_cont _ (hpos u hu)).mul ((dreal u).const_add 1).continuousAt).continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => edge_deriv w (hpos u hu)) ((ib.const_mul _).sub (im _))
  rw [intervalIntegral.integral_sub (ib.const_mul _) (im _), intervalIntegral.integral_const_mul] at eq
  unfold cutoff kernel
  rw [intervalIntegral.integral_add (ib.add ((im _).const_mul _)) ((im _).const_mul _),
    intervalIntegral.integral_add ib ((im _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linear_combination (norm := skip) eq / s w
  field_simp [s_ne w]
  ring

/-- Both cutoffs can move at arbitrary rates. No assumption about a Gamma evaluation. -/
theorem mellin (w : ℝ) (A B : ℂ) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cutoff w A B (a n) (b n)) l
      (𝓝 (Gamma (s w+2) * (1/s w + A + B*(s w+2)))) := by
  have hp : 0 < (s w+2).re := by norm_num [s,ix]
  have m := moment_limit hp ha hb
  have n := moment_limit (z := s w+2+1) (by simp; linarith [show (s w).re = -3/2 by norm_num [s,ix]]) ha hb
  have e := ((((edge_infty w).comp hb).sub ((edge_zero w).comp ha)).add m).div_const (s w)
  have h := (e.add (m.const_mul A)).add (n.const_mul B)
  rw [Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using hp.ne')),
    show (0 - 0 + Gamma (s w+2))/s w + A*Gamma (s w+2) + B*((s w+2)*Gamma (s w+2)) =
      Gamma (s w+2) * (1/s w + A + B*(s w+2)) by ring] at h
  apply h.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with j hj aj bj using (cutoff_eq w A B hj ((le_of_lt aj).trans bj)).symm

def J (w : ℝ) := -(1/4:ℂ) * ((ix w+5/2) / (ix w-3/2)) * Gamma (1/2 + ix w)

/-- After extracting exp(-i a π/4 + a πw/2), the rotation contributes -1. -/
lemma quadratic (w : ℝ) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => -cutoff w (1/4) 0 (a n) (b n)) l (𝓝 (J w)) := by
  have h := (mellin w (1/4) 0 ha hb).neg
  rw [show s w+2 = 1/2+ix w by unfold s; ring] at h
  convert h using 2
  unfold J
  have hn := s_ne w
  rw [show ix w-3/2 = s w from rfl, show ix w+5/2 = s w+4 by unfold s; ring]
  field_simp [hn]
  ring

def Q (w : ℝ) (r t u : ℂ) :=
  2 * Complex.sinh ((Real.pi:ℂ)*w/2 - I*Real.pi/4) * Gamma (1/2+ix w) *
    (1/2 + ix w + (1/r+1/t+1/u) + 1/(s w*r*t*u))

/-- B.5–6 with Px used as the variable. The common scale is stripped.
The difference of the two contour phases is 2 sinh. -/
lemma cubic (w : ℝ) (r t u : ℂ) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => (2 * Complex.sinh ((Real.pi:ℂ)*w/2 - I*Real.pi/4)) *
       cutoff w (r*t+r*u+t*u) (r*t*u) (a n) (b n)) l (𝓝 (r*t*u*Q w r t u)) := by
  have h := (mellin w (r*t+r*u+t*u) (r*t*u) ha hb).const_mul
    (2 * Complex.sinh ((Real.pi:ℂ)*w/2 - I*Real.pi/4))
  rw [show s w+2 = 1/2+ix w by unfold s; ring] at h
  convert h using 2
  unfold Q
  field_simp [s_ne w]
  ring

end Clock
