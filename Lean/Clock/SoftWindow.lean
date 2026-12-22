module
public import Clock.Waveforms

/-! Soft mixing at finite endpoints. For x = −kη > 0 and Re z > 0
the light leg and Schläfli kernel use the same tilt z. Green's identity
on [a,b] produces the finite part compatible with the Mellin prescription.
The derivative coupling has an ordinary absolutely convergent integral.
The window below concerns the projected soft mixing vertex. -/
open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD
namespace Window

def U (m : ℝ) (z : ℂ) (x : ℝ) := Schlafli.kernel m (z*x/2)
def W (m : ℝ) (z : ℂ) (x : ℝ) := z*x/2 * Schlafli.velocity m (z*x/2)
def F (s z : ℂ) (x : ℝ) := (x:ℂ)^s * exp (-(z*x))

/-- K D[(1+zx)F] − (1+zx)F DK, with D = x ∂x. -/
def flux (s : ℂ) (m : ℝ) (z : ℂ) (x : ℝ) :=
  F s z x * ((s*(1+z*x) - (z*x)^2) * U m z x - (1+z*x) * W m z x)

def base (l m : ℝ) (z : ℂ) (x : ℝ) := (1+z*x)*integrand (a l) m z x
def dot (l m : ℝ) (z : ℂ) (x : ℝ) := (z*x)^2*integrand (a l) m z x

variable {m x : ℝ} {z : ℂ}

lemma modes (hm : m ≠ 0) (hz : 0 < z.re) (hx : 0 < x) :
    HasDerivAt (U m z) (W m z x / x) x ∧
    HasDerivAt (W m z) (((z*x)^2-(m:ℂ)^2)*U m z x/x) x := by
  have h : 0 < (z*x/2).re := by simpa using half_pos (mul_pos hz hx)
  obtain ⟨k,v⟩ := Schlafli.equation m hm h
  have d := ((dreal x).const_mul z).div_const 2
  have nx := ofReal_ne_zero.mpr hx.ne'
  have nz : z ≠ 0 := ne_of_apply_ne re hz.ne'
  constructor
  · apply (k.scomp x d).congr_deriv
    simp only [smul_eq_mul,W]
    field_simp
  · apply (d.mul (v.scomp x d)).congr_deriv
    simp only [smul_eq_mul,U,Function.comp_apply]
    field_simp
    ring

lemma leg (l : ℝ) (z : ℂ) (hx : 0 < x) :
    HasDerivAt (F (a l) z) ((a l - z*x)*F (a l) z x/x) x := by
  have ne : a l ≠ 0 := ne_of_apply_ne re (by norm_num [a,ix])
  have nx := ofReal_ne_zero.mpr hx.ne'
  apply ((hasDerivAt_ofReal_cpow_const hx.ne' ne).mul
    ((dreal x).const_mul z).neg.cexp).congr_deriv
  simp only [F,Pi.neg_apply,cpow_sub _ _ nx,cpow_one]
  field_simp
  ring

lemma form (l m : ℝ) (hz : 0 < z.re) (hx : 0 < x) :
    integrand (a l) m z x = F (a l) z x * U m z x / x := by
  rw [Schlafli.integrand_eq m _ hz hx,cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
  unfold F U
  ring

lemma green (l : ℝ) (hm : m ≠ 0) (hz : 0 < z.re) (hx : 0 < x) :
    HasDerivAt (flux (a l) m z)
      (denom (a l) m * base l m z x - (2*a l+3)*dot l m z x) x := by
  obtain ⟨dU,dW⟩ := modes hm hz hx
  have d := (dreal x).const_mul z
  have b := d.const_add 1
  apply ((leg l z hx).mul ((((b.const_mul (a l)).sub (d.pow 2)).mul dU).sub
    (b.mul dW))).congr_deriv
  simp only [base,dot,denom,form l m hz hx,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [ofReal_ne_zero.mpr hx.ne']
  ring

def part (l m : ℝ) (z : ℂ) (p q : ℝ) :=
  (∫ x in p..q, base l m z x) -
    (flux (a l) m z q - flux (a l) m z p) / denom (a l) m

lemma part_eq (l : ℝ) (hm : m ≠ 0) (hz : 0 < z.re) {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) :
    part l m z p q = (2*a l+3)*(∫ x in p..q, dot l m z x) / denom (a l) m := by
  have pos (x : ℝ) (hx : x ∈ uIcc p q) : 0 < x :=
    hp.trans_le ((uIcc_of_le hq ▸ hx : x ∈ Icc p q).1)
  have c : ContinuousOn (integrand (a l) m z) (uIcc p q) := by
    have cf : ContinuousOn (F (a l) z) (uIcc p q) :=
      fun x hx => (leg l z (pos x hx)).continuousAt.continuousWithinAt
    have cu : ContinuousOn (U m z) (uIcc p q) :=
      fun x hx => (modes hm hz (pos x hx)).1.continuousAt.continuousWithinAt
    exact ((cf.mul cu).div continuous_ofReal.continuousOn
      (fun x hx => ofReal_ne_zero.mpr (pos x hx).ne')).congr (fun x hx => form l m hz (pos x hx))
  have b : IntervalIntegrable (base l m z) volume p q :=
    (((show Continuous (fun x : ℝ => 1+z*x) by fun_prop).continuousOn).mul c).intervalIntegrable
  have d : IntervalIntegrable (dot l m z) volume p q :=
    (((show Continuous (fun x : ℝ => (z*x)^2) by fun_prop).continuousOn).mul c).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => green l hm hz (pos x hx)) ((b.const_mul _).sub (d.const_mul _))
  rw [intervalIntegral.integral_sub (b.const_mul _) (d.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  have hne : denom (a l) m ≠ 0 := by rw [den_eq]; exact mul_ne_zero (delta_ne _) (delta_ne _)
  rw [part,← e]
  field_simp
  ring

lemma dot_integrable (l m : ℝ) (hz : 0 < z.re) :
    IntegrableOn (dot l m z) (Ioi 0) := by
  have hs : 0 < (a l+2).re := by norm_num [a,ix]
  have i : IntegrableOn (integrand (a l+2) m z) (Ioi 0) :=
    (fubini hs m hz).integral_prod_right.const_mul (1/2:ℂ)
  apply (i.const_mul (z^2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [dot,Schlafli.integrand_eq m _ hz (mem_Ioi.mp hx)]
  rw [show a l+2-1=a l-1+2 by ring,cpow_add _ _ (ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'),
    cpow_ofNat]
  ring

variable {u v : ℝ → ℝ}

lemma dot_limit (l m : ℝ) (hz : 0 < z.re) (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0))
    (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => ∫ x in u r..v r, dot l m z x) (𝓝[>] 0) (𝓝 (dotTime l m z)) := by
  have hi := dot_integrable l m hz
  have ii (p q : ℝ) (hp : 0 ≤ p) (hq : p ≤ q) :
      IntervalIntegrable (dot l m z) volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hq).mpr
      (hi.mono_set fun _ h' => lt_of_le_of_lt hp h'.1)
  have hbig := intervalIntegral_tendsto_integral_Ioi 0 hi hv
  have hsmall : Tendsto (fun r : ℝ => ∫ x in (0:ℝ)..r, dot l m z x) (𝓝[>] 0) (𝓝 0) := by
    have h := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
      (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := dot l m z)
      (measure_singleton 0) (by simpa using ii 0 1 le_rfl zero_le_one)).tendsto
    rw [intervalIntegral.integral_same] at h
    exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have h := hbig.sub (hsmall.comp hu)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hu.eventually self_mem_nhdsWithin, hu.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hv.eventually (eventually_ge_atTop 1)]
    with r hr hw hg
  have h0 : 0 < u r := hr
  have h1 : u r ≤ v r := (le_of_lt hw).trans hg
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h0.le)
    (ii _ _ h0.le h1), add_sub_cancel_left]

lemma part_limit (l : ℝ) (hm : m ≠ 0) (hz : 0 < z.re)
    (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => part l m z (u r) (v r)) (𝓝[>] 0) (𝓝 (extended (a l) m z)) := by
  have h := ((dot_limit l m hz hu hv).const_mul (2*a l+3)).div_const (denom (a l) m)
  rw [shifted l m hz,
    show (2*a l+3)*(z^(-a l)*moment (a l+2) m) / denom (a l) m =
      extended (a l) m z by unfold extended cont; ring] at h
  apply h.congr'
  filter_upwards [hu.eventually self_mem_nhdsWithin,hu.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)),hv.eventually (eventually_ge_atTop 1)]
    with r hr hw hg
  exact (part_eq l hm hz hr ((le_of_lt hw).trans hg)).symm

end Window

def branchWindow (l m : ℝ) (j : ℂ) (e p q : ℝ) :=
  exp (j*Real.pi/4)/(2*S)*Window.part l m (InIn.tilt j e) p q

def dotBranchWindow (α d l m : ℝ) (j : ℂ) (e p q : ℝ) :=
  exp (j*Real.pi/4)/(2*S)*(dotCoupling α d l m *
    (∫ x in p..q, Window.dot l m (InIn.tilt j e) x))

def bothWindow (α d l m y e p q : ℝ) :=
  (conj (late (-y))*branchWindow l m (-I) e p q - late y*branchWindow l m I e p q) +
  (conj (late (-y))*dotBranchWindow α d l m (-I) e p q - late y*dotBranchWindow α d l m I e p q)

variable {u v : ℝ → ℝ}

lemma branchWindow_limit (l m : ℝ) (j : ℂ) (e : ℝ) (hm : m ≠ 0)
    (hz : 0 < (InIn.tilt j e).re)
    (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => branchWindow l m j e (u r) (v r)) (𝓝[>] 0) (𝓝 (branch l m j e)) :=
  (Window.part_limit l hm hz hu hv).const_mul _

lemma dotBranchWindow_limit (α d l m : ℝ) (j : ℂ) (e : ℝ)
    (hz : 0 < (InIn.tilt j e).re)
    (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => dotBranchWindow α d l m j e (u r) (v r)) (𝓝[>] 0)
      (𝓝 (dotBranch α d l m j e)) :=
  ((Window.dot_limit l m hz hu hv).const_mul _).const_mul _

/-- Remove both time cutoffs at fixed positive tilt. The two endpoints may
approach their limits at unrelated rates, including the hard-time choices
a/P and a⁻¹/P. -/
theorem bothWindow_limit (α d l m y e : ℝ) (hm : m ≠ 0) (he : 0 < e)
    {u v : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun a => bothWindow α d l m y e (u a) (v a)) (𝓝[>] 0) (𝓝 (both α d l m y e)) := by
  have hp : 0 < (InIn.tilt I e).re := by simpa [InIn.tilt] using he
  have hn : 0 < (InIn.tilt (-I) e).re := by simpa [InIn.tilt] using he
  exact (((branchWindow_limit l m (-I) e hm hn hu hv).const_mul (conj (late (-y)))).sub
    ((branchWindow_limit l m I e hm hp hu hv).const_mul (late y))).add
    (((dotBranchWindow_limit α d l m (-I) e hn hu hv).const_mul (conj (late (-y)))).sub
      ((dotBranchWindow_limit α d l m I e hp hu hv).const_mul (late y)))


namespace Window
open Schlafli

variable {z : ℂ}

private lemma scaled_real (z : ℂ) (x t : ℝ) :
    (-(z*x/2)*freq t).re = (-(z.re/2)*(t+1/t))*x := by
  rw [freq,← ofReal_one,← ofReal_div,← ofReal_add, mul_re,neg_re,div_ofNat_re]
  simp
  ring_nf

/-- Along each tilted ray all derivatives of the Schläfli integral decay.
For x ≥ 1 its value at x = 1 supplies the integrable absolute majorant. -/
lemma mode_decay (m : ℝ) (n : ℕ) (hz : 0 < z.re) :
    Tendsto (fun x : ℝ => modeInt m n (z*x/2)) atTop (𝓝 0) := by
  have h : 0 < (z/2).re := by simpa using half_pos hz
  have d : Tendsto (fun x : ℝ => modeInt m n (z*x/2)) atTop
      (𝓝 (∫ _ in Ioi (1:ℝ), (0:ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (F := fun x : ℝ => modeTerm m n (z*x/2)) (f := fun _ => (0:ℂ))
      (fun t => ‖modeTerm m n (z/2) t‖) _ _ (mode_int m n h).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      have neg : -(z.re/2)*(t+1/t) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hz)) (by positivity)
      have e : Tendsto (fun x : ℝ => exp (-(z*x/2)*freq t)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [norm_exp,scaled_real]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg neg)
      simpa only [mul_zero,modeTerm] using
        ((e.const_mul ((t:ℂ)^(ix m-1))).const_mul ((-freq t)^n))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (mode_int m n (z := z*x/2) (by simpa using half_pos (mul_pos hz hx))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      simp only [modeTerm,norm_mul,norm_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp,scaled_real,show (-(z/2)*freq t).re = -(z.re/2)*(t+1/t) by
        simpa using scaled_real z 1 t]
      have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hz).le)
        (show 0 ≤ t+1/t by positivity)
      exact (mul_le_mul_of_nonpos_left hx hneg).trans_eq (mul_one _)
  simpa using d

lemma leg_decay (s : ℂ) (hz : 0 < z.re) (n : ℕ) :
    Tendsto (fun x : ℝ => F s z x * (z*x)^n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re+n) _ hz).mul_const (‖z‖^n)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [F,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,norm_exp,norm_pow,norm_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos hx,Real.rpow_add hx,Real.rpow_natCast,neg_re,mul_re]
  simp only [ofReal_re,ofReal_im,mul_zero,sub_zero]
  ring_nf

lemma flux_decay (s : ℂ) (m : ℝ) (hz : 0 < z.re) :
    Tendsto (flux s m z) atTop (𝓝 0) := by
  have k : Tendsto (U m z) atTop (𝓝 0) := by
    simpa [U,kernel,mode_zero] using!
      (((mode_decay m 0 hz).add (mode_decay (-m) 0 hz)).div_const 2)
  have v : Tendsto (fun x : ℝ => velocity m (z*x/2)) atTop (𝓝 0) := by
    simpa [velocity] using (((mode_decay m 1 hz).add (mode_decay (-m) 1 hz)).div_const 2)
  have h := (((((leg_decay s hz 0).add (leg_decay s hz 1)).const_mul s).sub
    (leg_decay s hz 2)).mul k).sub
    ((((leg_decay s hz 1).add (leg_decay s hz 2)).div_const 2).mul v)
  norm_num at h
  apply h.congr'
  filter_upwards with t
  unfold flux W
  ring_nf

/-- Only the late endpoint needs subtraction. Its local counterterm
is the flux of the same mode and light leg as in the integral. -/
def lower (l m : ℝ) (z : ℂ) (p q : ℝ) :=
  (∫ x in p..q, base l m z x) + flux (a l) m z p / denom (a l) m

lemma lower_limit (l : ℝ) {m : ℝ} (hm : m ≠ 0) (hz : 0 < z.re)
    (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => lower l m z (u r) (v r)) (𝓝[>] 0) (𝓝 (extended (a l) m z)) := by
  have h := (part_limit l hm hz hu hv).add
    (((flux_decay (a l) m hz).comp hv).div_const (denom (a l) m))
  rw [zero_div,add_zero] at h
  apply h.congr'
  filter_upwards with r
  simp only [part,lower,Function.comp_apply]
  ring_nf

end Window

def branchLower (l m : ℝ) (j : ℂ) (e p q : ℝ) :=
  exp (j*Real.pi/4)/(2*S)*Window.lower l m (InIn.tilt j e) p q

def bothLower (α d l m y e p q : ℝ) :=
  (conj (late (-y))*branchLower l m (-I) e p q - late y*branchLower l m I e p q) +
  (conj (late (-y))*dotBranchWindow α d l m (-I) e p q - late y*dotBranchWindow α d l m I e p q)

lemma branchLower_limit (l m : ℝ) (j : ℂ) (e : ℝ) (hm : m ≠ 0)
    (hz : 0 < (InIn.tilt j e).re)
    (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun r => branchLower l m j e (u r) (v r)) (𝓝[>] 0) (𝓝 (branch l m j e)) :=
  (Window.lower_limit l hm hz hu hv).const_mul _

/-- On the real x axis, the tilted early endpoint requires no subtraction. -/
theorem bothLower_limit (α d l m y e : ℝ) (hm : m ≠ 0) (he : 0 < e)
    {u v : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝[>] 0)) (hv : Tendsto v (𝓝[>] 0) atTop) :
    Tendsto (fun a => bothLower α d l m y e (u a) (v a)) (𝓝[>] 0) (𝓝 (both α d l m y e)) := by
  have hp : 0 < (InIn.tilt I e).re := by simpa [InIn.tilt] using he
  have hn : 0 < (InIn.tilt (-I) e).re := by simpa [InIn.tilt] using he
  exact (((branchLower_limit l m (-I) e hm hn hu hv).const_mul (conj (late (-y)))).sub
    ((branchLower_limit l m I e hm hp hu hv).const_mul (late y))).add
    (((dotBranchWindow_limit α d l m (-I) e hn hu hv).const_mul (conj (late (-y)))).sub
      ((dotBranchWindow_limit α d l m I e hp hu hv).const_mul (late y)))

end Clock.BD
