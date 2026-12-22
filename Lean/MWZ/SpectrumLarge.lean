module
public import MWZ.SpectrumRate
/-! Restore the phases and compare the absolute error to the leading
collapsed expression. No division by a wave or by a vertex coefficient. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed Clock.Paper
variable (K : Mom) (hj : 0<mag (K 1)) (hl : 0<mag (K 3)) (α c : ℝ) {Λ l m : ℝ}
  (hΛ : 0<Λ) (hm : 0<m) (hr : m<l)

def branchValue (K : Mom) (α Λ c l m v : ℝ) :=
  Flux.envelope (mag (K 1)) * Flux.envelope (mag (K 3)) *
    (↑(mag (K 3)/mag (K 1):ℝ):ℂ)^(-ix (l-v)) * extra α Λ c l m v

def oscillation (K : Mom) (α Λ c l m : ℝ) :=
  ∑ u : Bool, (branchValue K α Λ c l m (index m u) + conj (branchValue K α Λ c l m (index m u)))

theorem restore (p : Model) (ha : p.α ≠ 0) :
    Trace.harmonics p K = oscillation K p.α p.Λ p.c p.l p.m := by
  unfold Trace.harmonics oscillation
  apply Finset.sum_congr rfl
  intro u _
  rw [Trace.mode,to_three p ha (Flux.index_sq u p)]
  rfl

include hj hl hΛ hm hr in
theorem wave_limit (u : Bool) :
    Tendsto (fun n : ℝ => (n:ℂ)*branchValue K α Λ c (n*l) (n*m) (index (n*m) u))
      atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℝ => (n:ℂ)*extra α Λ c (n*l) (n*m) (index (n*m) u))
      atTop (𝓝 0) := by
    cases u
    · simpa only [index,Bool.false_eq_true,ite_false,pow_one] using
        sum_decay α c hΛ (hm.trans hr) hm hr.ne' 1
    · exact diff_decay α c hΛ hr hm
  have z := (t.const_mul (Flux.envelope (mag (K 1)) * Flux.envelope (mag (K 3)))).norm
  rw [mul_zero,norm_zero] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply z.congr
  intro n
  simp only [branchValue,norm_mul,norm_cpow_eq_rpow_re_of_pos (div_pos hl hj),neg_re,ix,
    mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,neg_zero,Real.rpow_zero]
  ring

include hj hl hΛ hm hr in
theorem negligible :
    Tendsto (fun n : ℝ => (n:ℂ) * oscillation K α Λ c (n*l) (n*m)) atTop (𝓝 0) := by
  have v (u : Bool) := wave_limit K hj hl α c hΛ hm hr u
  have r (u : Bool) := (v u).add (Complex.continuous_conj.continuousAt.tendsto.comp (v u))
  simpa only [oscillation,Fintype.sum_bool,mul_add,Function.comp_apply,map_mul,conj_ofReal,
    map_zero,add_zero] using (r true).add (r false)

include hj hl hΛ hm hr in
theorem comparison {i j k r s : ℝ} (hi : 0 < i) (hj' : 0 < j) (hk : 0 < k) (hr' : 0 < r) (hs : 0 < s) :
    Tendsto (fun n : ℝ => (n:ℂ) * ((TeX.collapsedFinite α Λ c (n*l) (n*m) i j k r s:ℂ) -
      oscillation K α Λ c (n*l) (n*m) - TeX.collapsedWave α Λ c (n*l) (n*m) (i+j) (k+r)
        (i*j*k*r))) atTop (𝓝 0) := by
  have t := (AppendixA.leading α Λ c l m i j k r s hΛ hm hr hi hj' hk hr' hs).ofReal
  have x := t.sub (negligible K hj hl α c hΛ hm hr)
  rw [ofReal_zero,sub_zero] at x
  apply x.congr
  intro n
  rw [ofReal_mul,ofReal_sub,FiniteMatch.collapsed_eq]
  ring
end MWZ.Spectrum
