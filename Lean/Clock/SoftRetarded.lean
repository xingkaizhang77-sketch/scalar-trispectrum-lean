module
public import Clock.RoutedSK
/-! SK soft mixing at the open vertex. The source has a contact particular
solution with the phase of the interaction. Removing it makes the two
Wightman coefficients ordinary convergent integrals at the future endpoint.
The remaining retarded integral is quadratically small. -/
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn

variable {k m a : ℝ} {u du v dv F G : Wave}

private def maj (C t : ℝ) := C*(-t)^(-(1/2:ℝ))

private lemma maj_int (C x : ℝ) : IntervalIntegrable (maj C) volume x 0 := by
  have e := (intervalIntegral.intervalIntegrable_rpow' (a := -x) (b := 0)
    (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
  unfold maj
  simpa only [zero_sub,neg_neg,neg_zero] using e.const_mul C

private lemma maj_eval (C x : ℝ) :
    (∫ t in x..0, maj C t) = 2*C*Real.sqrt (-x) := by
  unfold maj
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun t : ℝ => t^(-(1/2:ℝ))),neg_zero,
    integral_rpow (.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
    Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),Real.sqrt_eq_rpow]
  ring

private lemma estimate (hv : Free k (Δ m) v dv) (hm : m ≠ 0) (hq : quad F) :
    ∃ b C : ℝ, b < 0 ∧ 0 ≤ C ∧ ∀ t ∈ Ioo b 0, ‖density v F t‖ ≤ maj C t := by
  obtain ⟨B,hB,H⟩ := hq.exists_pos
  obtain ⟨b,hb,HB⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp H.bound
  obtain ⟨A,hA,HA⟩ := (free_control hv hm b).1
  refine ⟨b,A*B,hb,mul_nonneg hA hB.le,?_⟩
  intro t ht
  have hn := neg_pos.mpr ht.2
  have h := mul_le_mul (HA t ht.1.le ht.2) (HB ht) (norm_nonneg _) (by positivity)
  unfold density maj
  rw [norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (-t)^4)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t),pow_succ (-t) 2,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le,Real.rpow_neg hn.le,← Real.sqrt_eq_rpow]
  have hr := Real.sqrt_pos.mpr hn
  field_simp
  rw [Real.sq_sqrt hn.le]
  have ht0 := ht.2.ne
  field_simp
  exact le_rfl

theorem density_int (hv : Free k (Δ m) v dv) (hm : m ≠ 0) (hf : Reg F) (hq : quad F)
    (ha : a < 0) : IntervalIntegrable (density v F) volume a 0 := by
  obtain ⟨b,C,hb,_,e⟩ := estimate hv hm hq
  have h := density_cont hv hf
  apply ((h.mono (negInterval ha hb)).intervalIntegrable).trans
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
  have w := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp (maj_int C b)
  apply w.mono' ((h.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact e t ht

/-- One half of the retarded integral after a particular solution has
been subtracted. Its order is strictly higher than both heavy powers. -/
theorem tail_quad (hu : Free k (Δ m) u du) (hv : Free k (Δ m) v dv) (hm : m ≠ 0)
    (hq : quad F) : quad (fun x => u x*(∫ t in x..0, density v F t)) := by
  obtain ⟨b,C,hb,hC,e⟩ := estimate hv hm hq
  obtain ⟨A,hA,h⟩ := (free_control hu hm b).1
  apply IsBigO.of_bound (2*A*C)
  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
  have hp := neg_pos.mpr hx.2
  have t : ‖∫ s in x..0, density v F s‖ ≤ ∫ s in x..0, maj C s := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx.2.le _ (maj_int C x)
    apply Eventually.of_forall
    intro s hs
    rcases hs.2.eq_or_lt with h0|hn
    · subst s
      simp [density,maj]
    · exact e s ⟨hx.1.trans hs.1,hn⟩
  rw [maj_eval] at t
  rw [norm_mul]
  apply (mul_le_mul (h x hx.1.le hx.2) t (norm_nonneg _) (by positivity)).trans
  rw [pow_succ (-x) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  linear_combination -2*A*C*x * Real.sq_sqrt hp.le


/-- The signs in (B.1) are recovered with l = −λ and A = i.
B multiplies the cosmic-time derivative of the external light leg. -/
def source (l : ℝ) (A B : ℂ) (U : Leg) : Wave :=
  fun x => power (ix l) x * (A*U.f x+B*vel U.v x)

def weight (l m : ℝ) (A N : ℂ) : ℂ :=
  A*N/((m:ℂ)^2+9/4-l^2+3*ix (-l))

def localTerm (l m : ℝ) (A N : ℂ) : Wave :=
  fun x => power (ix l) x * weight l m A N

def forcing (k l m : ℝ) (A N : ℂ) : Wave :=
  fun x => power (ix l) x * (A*N + (k*(x:ℂ))^2*weight l m A N)

private lemma phase_cont (l : ℝ) : Reg (power (ix l)) :=
  fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt

lemma source_reg (l : ℝ) (A B : ℂ) (U : Leg) : Reg (source l A B U) :=
  (phase_cont l).mul ((U.cf.const_mul _).add ((cvel U.cv).const_mul _))

lemma forcing_reg (k l m : ℝ) (A N : ℂ) : Reg (forcing k l m A N) := by
  apply (phase_cont l).mul
  fun_prop

/-- A single non-resonant particular solution cancels the whole zeroth
order source on both branches. Its k² contribution is retained. -/
def particular (k l m : ℝ) (A N : ℂ) : Sol k (Δ m) (forcing k l m A N) where
  f := localTerm l m A N
  v := fun x => (ix l * power (ix l) x/x)*weight l m A N
  first x hx := (power_deriv _ x hx).mul_const _
  second x hx := by
    have hx' := ofReal_ne_zero.mpr hx.ne
    have nz : (m:ℂ)^2+9/4-l^2+3*ix (-l) ≠ 0 := by
      simpa using bg_ne (-l) m
    have eq := div_mul_cancel₀ (A*N) nz
    change weight l m A N * _ = A*N at eq
    apply ((((power_deriv _ x hx).const_mul (ix l)).div (dreal x) hx').mul_const
      (weight l m A N)).congr_deriv
    simp only [forcing,localTerm,potential]
    field_simp
    unfold Δ ix at *
    push_cast at eq
    linear_combination power (l*I) x * eq +
      ((l:ℂ)^2-m^2)*power (l*I) x * weight l m A N * I_sq
  cf := forcing_reg _ _ _ _ _

lemma residual_quad {U : Leg} {N : ℂ} (h : Jet U.f U.v N) (k l m : ℝ) (A B : ℂ) :
    quad (source l A B U - forcing k l m A N) := by
  have p : bounded (power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp hx))]
    simp [ix]
  have ht : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  have b := (h.value.const_mul_left A).sub (h.slope.const_mul_left B)
  apply (p.times (b.sub (ht.const_mul_left ((k:ℂ)^2*weight l m A N)))).congr_left
  intro x
  simp only [Pi.sub_apply,source,forcing,vel,logDeriv]
  ring

theorem demodulate (l m : ℝ) (A N : ℂ) (x : ℝ) (hx : x < 0) :
    power (ix (-l)) x * localTerm l m A N x = weight l m A N := by
  unfold localTerm power
  rw [← mul_assoc,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr hx).ne')]
  simp [ix]


variable {D : Wave} (L : Kernel k (Δ m)) (P : Sol k (Δ m) D)

/-- Remove the upper bracket from each Wightman coefficient. -/
def coeff (a b : ℝ) (v dv F : Wave) :=
  (∫ t in a..b, density v (F-D) t) - bracket P v dv a

lemma coeff_finite (hv : Free k (Δ m) v dv) (hf : Reg F)
    {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    coeff P a b v dv F = (∫ t in a..b, density v F t) - bracket P v dv b := by
  have h : IntervalIntegrable _ volume _ _ := ((density_cont hv hf).mono (negInterval ha hb)).intervalIntegrable
  have d : IntervalIntegrable _ volume _ _ := ((density_cont hv P.cf).mono (negInterval ha hb)).intervalIntegrable
  unfold coeff
  rw [show density v (F-D) = fun t => density v F t-density v D t by
    ext t : 1; simp only [density,Pi.sub_apply]; ring,
    intervalIntegral.integral_sub h d,bracket_diff P hv a b ha hb]
  ring

lemma coeff_limit (hm : m ≠ 0) (hv : Free k (Δ m) v dv) (hf : Reg F)
    (hq : quad (F-D)) (ha : a < 0) :
    Tendsto (fun b => (∫ t in a..b, density v F t) - bracket P v dv b)
      future (𝓝 (coeff P a 0 v dv F)) := by
  have h := density_int hv hm (hf.sub P.cf) hq ha
  have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := a)
    (b₂ := 0) (a := a) (f := density v (F-D)) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right ha.le] using h)).tendsto
  apply ((e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ha))).sub_const
    (bracket P v dv a)).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact coeff_finite P hv hf ha hb

/-- The two factorized Wightman integrals. The upper limit is an
ordinary convergent integral after the explicitly derived subtraction. -/
def cut (a : ℝ) (F G : Wave) : Wave := fun x =>
  L.u x * coeff P a 0 L.v L.dv F - L.v x * coeff P a 0 L.u L.du G

def tail (R : Wave) : Wave := fun x =>
  L.v x * (∫ t in x..0, density L.u R t) - L.u x * (∫ t in x..0, density L.v R t)

lemma tail_small (hm : m ≠ 0) (hq : quad F) : quad (tail L F) :=
  (tail_quad L.hv L.hu hm hq).sub (tail_quad L.hu L.hv hm hq)

/-- The two split-contour integrals before removing the future cutoff. -/
def plus (a b : ℝ) (F G : Wave) : Wave := fun x =>
  L.u x * (∫ t in a..x, density L.v F t) +
    L.v x * ((∫ t in x..b, density L.u F t) - (∫ t in a..b, density L.u G t))

def minus (a b : ℝ) (F G : Wave) : Wave := fun x =>
  L.u x * ((∫ t in a..b, density L.v F t) - (∫ t in x..b, density L.v G t)) -
    L.v x * (∫ t in a..x, density L.u G t)

theorem from_ordered {t : ℂ} (w : Window (Δ m) t) (hf : Reg F) (hg : Reg G) :
    (w.solve (forward w L G) F hf).f = plus L w.a w.b F G ∧
    (w.solve (backward w L F) G hg).f = minus L w.a w.b F G := by
  constructor <;> ext x : 1
  · simp only [Window.solve,forward,left,right,combine,plus]
    ring
  · simp only [Window.solve,backward,left,right,combine,minus,
      show density (fun x => -L.v x) G = fun t => -density L.v G t by
        ext t : 1; simp [density,neg_div],intervalIntegral.integral_neg]
    ring

private lemma decompose (x : ℝ) (hx : x < 0) :
    L.u x * bracket P L.v L.dv x - L.v x * bracket P L.u L.du x = P.f x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  unfold bracket
  field_simp
  linear_combination P.f x * L.wr x hx

private lemma coeff_split (hv : Free k (Δ m) v dv) (hf : Reg F)
    (hm : m ≠ 0) (hq : quad (F-D)) (ha : a < 0) {x : ℝ} (hx : x < 0) :
    coeff P a 0 v dv F = (∫ t in a..x, density v F t) - bracket P v dv x +
      (∫ t in x..0, density v (F-D) t) := by
  rw [← coeff_finite P hv hf ha hx]
  have d := hf.sub P.cf
  have i : IntervalIntegrable _ volume _ _ := ((density_cont hv d).mono (negInterval ha hx)).intervalIntegrable
  unfold coeff
  rw [← intervalIntegral.integral_add_adjacent_intervals i (density_int hv hm d hq hx)]
  ring


/-- At a fixed past cutoff both full SK lines have the same Wightman
coefficients. Their retarded parts contain the same contact solution.
No endpoint flux is set to zero in obtaining these limits. -/
theorem both (hm : m ≠ 0) (hf : Reg F) (hg : Reg G) (hF : quad (F-D)) (hG : quad (G-D))
    (ha : a < 0) (x : ℝ) (hx : x < 0) :
    Tendsto (fun b => plus L a b F G x) future
      (𝓝 (P.f x + cut L P a F G x + tail L (F-D) x)) ∧
    Tendsto (fun b => minus L a b F G x) future
      (𝓝 (P.f x + cut L P a F G x + tail L (G-D) x)) := by
  have ea := decompose L P x hx
  constructor
  · have h := (((coeff_limit P hm L.hu hf hF hx).sub
      (coeff_limit P hm L.hu hg hG ha)).const_mul (L.v x)).const_add
        (L.u x * ∫ t in a..x, density L.v F t)
    simp only [sub_sub_sub_cancel_right] at h
    unfold plus cut tail
    convert h using 2
    rw [coeff_split P L.hv hf hm hF ha hx, coeff_split P L.hu hf hm hF hx hx,
      intervalIntegral.integral_same,← ea]
    ring
  · have h := (((coeff_limit P hm L.hv hf hF ha).sub
      (coeff_limit P hm L.hv hg hG hx)).const_mul (L.u x)).sub_const
        (L.v x * ∫ t in a..x, density L.u G t)
    simp only [sub_sub_sub_cancel_right] at h
    unfold minus cut tail
    convert h using 2
    rw [coeff_split P L.hu hg hm hG ha hx, coeff_split P L.hv hg hm hG hx hx,
      intervalIntegral.integral_same,← ea]
    ring

/-- For either linear combination of ξ and ξ̇, the only leading
nonlocal powers come from a common Wightman pair. In units
x = k_soft η the two remainders are O(x²), whereas the homogeneous
modes have powers 3/2 ± iμ. -/
theorem mixing (hm : m ≠ 0) (ha : a < 0) (l : ℝ) (A B : ℂ) :
    let N := extNorm k
    let F := source l A B (external k (-1) (by norm_num))
    let G := source l A B (external k 1 (by norm_num))
    let W := cut L (particular k l m A N) a F G
    ∃ R S : Wave, quad R ∧ quad S ∧
      ∀ x : ℝ, x < 0 →
        Tendsto (fun b => plus L a b F G x) future
          (𝓝 (localTerm l m A N x + W x + R x)) ∧
        Tendsto (fun b => minus L a b F G x) future
          (𝓝 (localTerm l m A N x + W x + S x)) := by
  intro N F G W
  let D := forcing k l m A N
  have hf : quad (F-D) :=
    residual_quad (U := external k (-1) (by norm_num)) (light_jet k (-1) N (by norm_num)) k l m A B
  have hg : quad (G-D) :=
    residual_quad (U := external k 1 (by norm_num)) (light_jet k 1 N (by norm_num)) k l m A B
  exact ⟨tail L (F-D),tail L (G-D),tail_small L hm hf,tail_small L hm hg,
    both L (particular k l m A N) hm (source_reg _ _ _ _) (source_reg _ _ _ _) hf hg ha⟩

end Clock.Bulk.SoftRetarded
