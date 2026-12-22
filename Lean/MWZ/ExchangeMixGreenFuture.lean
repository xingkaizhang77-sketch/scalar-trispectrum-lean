module
public import MWZ.ExchangeMixGreenDefect

/-! Cancellation at the common final end. The two exact hard lines
share their local and oscillating parts. The external legs share their
constant and have no linear Taylor coefficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeCarrier
open Clock.Bulk.SoftRetarded

variable {p : Model} {P : Bool → Wave} {R v e : ℝ} {U : Wave} {M : ℝ}
  (hp : Physical p P) (hR : 0<R)

lemma axis : Tendsto (fun x : ℝ => (x:ℂ)) future (𝓝 0) := by
  simpa using continuous_ofReal.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio (0:ℝ)) (a:=0))

lemma quad_leg (a : Bool) (R t : ℝ) :
    ‖(Dyson.leg R a).f t-extNorm R‖ ≤ (3*‖extNorm R‖*‖(R:ℂ)‖^2)*‖(t:ℂ)‖^2 := by
  let z := I*R*(Dyson.branchSign a*t)
  have h : z.re=0 := by cases a <;> simp [z,Dyson.branchSign]
  have b : ‖Dyson.branchSign a‖=1 := by cases a <;> simp [Dyson.branchSign]
  have k : (Dyson.leg R a).f t-extNorm R = extNorm R*((1+z)*exp (-z)-1) := by
    simp only [z,Dyson.leg,Bulk.external,light,plane,neg_mul,mul_assoc]
    ring
  rw [k,norm_mul]
  apply (mul_le_mul_of_nonneg_left (ExchangeAbel.light_taylor z h) (norm_nonneg _)).trans_eq
  simp only [z,norm_mul,norm_I,b]
  ring

lemma vel_leg (a : Bool) (R t : ℝ) :
    ‖(t:ℂ)*(Dyson.leg R a).v t‖ ≤ (‖extNorm R‖*‖(R:ℂ)‖^2)*‖(t:ℂ)‖^2 := by
  simp only [Dyson.leg,Bulk.external,light,plane,phase_eq,mul_assoc (speed a),
    ← ofReal_mul R t,norm_mul,norm_pow,speed_im]
  exact le_of_eq (by ring)

include hp hR
lemma quad_vanish (a : Bool) (v : ℝ) (u : ∀ t, ‖U t‖ ≤ M*‖(t:ℂ)‖^2) :
    Tendsto (fun t => Bulk.power (Δ v) t / (t:ℂ)^3 * U t * G p P R a t) future (𝓝 0) := by
  obtain ⟨B,k,m⟩ := local_bound hp (!a) hR
  have n : 0≤M := by simpa using le_trans (norm_nonneg _) (u 1)
  have l : Tendsto (fun t : ℝ => (-t)^(1/2:ℝ)) future (𝓝 0) := by
    have t : Tendsto (fun t : ℝ => -t) future (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)) (a:=0))).neg
    simpa using! (Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).tendsto.comp t
  have d := l.mul_const (M * (‖SoftRetarded.dilation R p.l‖*B))
  rw [zero_mul] at d
  apply squeeze_zero_norm' _ d
  filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with t ht
  have z := m (R*t) (mul_neg_of_pos_of_neg hR ht.2) (by nlinarith [ht.1])
  rw [norm_mul,norm_mul,G,norm_conj,rescale,norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (u t) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left z (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
  have y := neg_pos.mpr ht.2
  rw [norm_div,Bulk.power,norm_cpow_eq_rpow_re_of_pos y,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg ht.2,show (Δ v).re=3/2 by norm_num [Δ,ix],
    show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add y,Real.rpow_one]
  field_simp [ht.2.ne]

lemma line_gap (v : ℝ) :
    Tendsto (fun t => Bulk.power (Δ v) t / (t:ℂ)^3 * (G p P R true t-G p P R false t))
      future (𝓝 0) := by
  have k : Tendsto (fun t => R*t) future future := by
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s:=Iio (0:ℝ)) (a:=0))).const_mul R
    exact Eventually.mono self_mem_nhdsWithin fun _ h => mul_neg_of_pos_of_neg hR h
  have a : Tendsto (fun t => (P false (R*t)-P true (R*t))/Bulk.power (3/2) (R*t)) future (𝓝 0) := by
    have m := ((hp.asymptote false).sub (hp.asymptote true)).comp k
    simpa only [sub_zero,Function.comp_apply,sub_sub_sub_cancel_right,← sub_div] using! m
  have d := a.norm.mul_const (‖SoftRetarded.dilation R p.l‖*‖(R:ℂ)^(3/2:ℂ)‖)
  rw [norm_zero,zero_mul] at d
  apply squeeze_zero_norm' _ d
  filter_upwards [self_mem_nhdsWithin] with t ht
  have y := neg_pos.mpr (mem_Iio.mp ht)
  simp only [G,Bool.not_true,Bool.not_false,← map_sub,rescale,← mul_sub,norm_mul,norm_div,
    norm_conj,power_scaled hR ht,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg (mem_Iio.mp ht)]
  rw [Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos y,norm_cpow_eq_rpow_re_of_pos y,
    show (Δ v).re=3/2 by norm_num [Δ,ix],show (3/2:ℂ).re=3/2 by norm_num]
  have h : (-t)^((3:ℝ)/2)*(-t)^((3:ℝ)/2)=(-t)^3 := by
    rw [← Real.rpow_add y,show (3/2:ℝ)+3/2=↑(3:ℕ) by norm_num,Real.rpow_natCast]
  have w : 0<‖(R:ℂ)^(3/2:ℂ)‖ :=
    norm_pos_iff.mpr (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hR.ne')))
  apply le_of_eq
  field_simp
  rw [sq,h]
  field_simp [(mem_Iio.mp ht).ne]

lemma X_zero (v : ℝ) : Tendsto (X p P R v) future (𝓝 0) := by
  have term (a : Bool) := quad_vanish hp hR a v
    (U:=fun t => (Dyson.leg R a).f t-extNorm R) (quad_leg a R)
  have k := ((term true).sub (term false)).add ((line_gap hp hR v).const_mul (extNorm R))
  rw [mul_zero,sub_zero,add_zero] at k
  apply k.congr
  intro t
  unfold X Xone
  ring

lemma L_zero (v : ℝ) : Tendsto (times (L p P R v)) future (𝓝 0) := by
  have term (a : Bool) := quad_vanish hp hR a v
    (U:=fun t => (t:ℂ)*(Dyson.leg R a).v t) (vel_leg a R)
  have k := (term false).sub (term true)
  rw [sub_zero] at k
  apply k.congr
  intro t
  unfold times L Lone lhs
  ring

end MWZ.ExchangeSqueezed
