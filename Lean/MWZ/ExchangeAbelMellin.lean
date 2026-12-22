module
public import MWZ.ExchangeAbelDE
/-! The translated light and square sources at an arbitrary purely
imaginary Mellin weight. The weight affects the recurrence coefficients,
but does not change the absolute-value envelope on the negative axis. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel.Mellin
open MWZ.Spectrum
variable {K : Wave} {v : ℂ} (z : ℂ) (hz : z.re=0)
include hz

lemma zeroth_vanish {U : ℝ → Wave} {c : ℝ → ℝ}
    (g : ∀ {q : ℝ}, 0<q → Growth (U q) 2 (c q))
    (small : Tendsto c pos0 (𝓝 0)) (hK : ∀ q, 0≤(K q).re) :
    Tendsto (fun q => moment 0 z (K q) (U q)) pos0 (𝓝 0) := by
  have h := past_rpow (show z.re+2-4 < -1 by norm_num [hz])
  have a := small.mul_const (∫ t in Iic (-1:ℝ), (-t)^(z.re+2-4))
  rw [zero_mul] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (h.const_mul (c q))
    ((ae_restrict_mem measurableSet_Iic).mono fun _ hx =>
      low_bound (g (mem_Ioi.mp hq)) hx (hK q))

lemma light_zero (σ : ℂ) (hσ : σ^2=1) (hK : ∀ q, 0≤(K q).re) :
    Tendsto (fun q => moment 0 z (K q) (lightSource σ q)) pos0 (𝓝 0) :=
  zeroth_vanish z hz (fun hq => light_growth σ hσ hq)
    (by simpa only [mul_zero] using root_zero.const_mul 3) hK

lemma lightSource_anchor (σ : ℂ) (hσ : σ^2=1) :
    Tendsto (fun q => moment 0 z 1 (lightSource σ q)) pos0 (𝓝 0) :=
  light_zero (K:=fun _ => 1) z hz σ hσ (fun _ => by norm_num)

lemma squareSource_anchor (σ : ℂ) (hi : σ.im=0) :
    Tendsto (fun q => moment 0 z 1 (squareSource σ q)) pos0 (𝓝 0) :=
  zeroth_vanish z hz (K:=fun _ => 1) (fun hq => square_growth σ hi hq) root_zero
    (fun _ => by norm_num)

theorem squareSource_reads (n : ℕ) (σ : ℂ) (hi : σ.im=0) (hK : ∀ q, (K q).re=0)
    (d : Tendsto K pos0 (𝓝 v)) (hv : v≠0) :
    Reads (fun q e => moment n z (freq K q e) (squareSource σ q)) 0 := by
  let J := fun q : ℝ => K q + (-I*σ*q)
  have hj : ∀ q, (J q).re=0 := fun q => by simp [J,hK,hi]
  have l : Tendsto J pos0 (𝓝 v) := by
    have u : Tendsto (fun q : ℝ => (q:ℂ)) pos0 (𝓝 0) := by
      simpa only [ofReal_zero] using ((continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ))))
    simpa only [J,mul_zero,add_zero] using d.add (u.const_mul (-I*σ))
  have t : Tendsto (fun q : ℝ => (q:ℂ)^2/(q:ℂ)^(3/2:ℂ)) pos0 (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (root_zero.congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hq => (square_ratio (mem_Ioi.mp hq)).symm))
  have m := (frozen t).mul (plain_reads (n+2) z (by norm_num [hz]) hj l hv)
  rw [zero_mul] at m
  apply m.congr
  refine .of_forall fun q => .of_forall fun e => ?_
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [entry,pw,squareSource]
  rw [show freq J q e * x =
    freq K q e * x + -I*σ*q*x by unfold freq J;ring,exp_add,pow_add]
  ring

omit hz in
lemma light_endpoint (n : ℕ) (σ : ℂ) (hσ : σ^2=1) (d : Tendsto K pos0 (𝓝 v)) :
    Reads (fun q e => entry n z (freq K q e) (lightSource σ q) (-1)) 0 := by
  have u := frozen (light_point σ hσ (le_refl (-1:ℝ)))
  have a := (((const (((-1:ℝ):ℂ)^n)).mul
    (((frequency d).mul (const ((-1:ℝ):ℂ))).exp)).mul u).div
      (const (((-1:ℝ):ℂ)^4)) (by norm_num)
  rw [mul_zero,zero_div] at a
  simp [entry,pw,Bulk.power] at a ⊢
  exact a

theorem lightSource_reads (n : ℕ) (σ : ℂ) (hσ : σ^2=1) (hK : ∀ q, (K q).re=0)
    (d : Tendsto K pos0 (𝓝 v)) (hv : v≠0) :
    Reads (fun q e => moment n z (freq K q e) (lightSource σ q)) 0 := by
  induction n with
  | zero =>
    refine ⟨fun q => moment 0 z (K q) (lightSource σ q),?_,light_zero z hz σ hσ (fun q => (hK q).ge)⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact low_eval (light_growth σ hσ (mem_Ioi.mp hq)) (by norm_num [hz]) hK q
  | succ n h =>
    have hi : σ.im=0 := by rcases sq_eq_one_iff.mp hσ with rfl|rfl <;> simp
    have a := (((light_endpoint z (n+1) σ hσ d).sub
      ((const ((n:ℂ)+z-3)).mul h)).sub (squareSource_reads z hz n σ hi hK d hv)).div (frequency d) hv
    simp only [mul_zero,sub_zero,zero_div] at a
    apply a.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (step n z (freq_pos hK q (mem_Ioi.mp he)) (light_growth σ hσ (mem_Ioi.mp hq))
      (fun _ h => light_diff σ hσ q h) ((square_growth σ hi hq).integrable n z (freq_pos hK q he))).symm
lemma light_bound (σ : ℂ) (hσ : σ^2=1) : Forcing z (lightSource σ) :=
  ⟨fun n _ _ hq hw => (light_growth σ hσ hq).integrable n _ hw,lightSource_anchor z hz σ hσ,
    fun n _ _ hK d hv => lightSource_reads z hz n σ hσ hK d hv⟩

lemma square_bound (σ : ℂ) (hi : σ.im=0) : Forcing z (squareSource σ) :=
  ⟨fun n _ _ hq hw => (square_growth σ hi hq).integrable n _ hw,squareSource_anchor z hz σ hi,
    fun n _ _ hK d hv => squareSource_reads z hz n σ hi hK d hv⟩
end MWZ.ExchangeAbel.Mellin

