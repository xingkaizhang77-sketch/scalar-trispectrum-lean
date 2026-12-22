module
public import MWZ.ExchangeAbelMoment
/-! The two Fourier sources after subtracting the common light-field value.
Their quadratic bounds hold for arbitrarily early times. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum

def lightSource (σ : ℂ) (q t : ℝ) :=
  ((1+I*σ*q*t)*exp (-I*σ*q*t) - 1) / (q:ℂ)^(3/2:ℂ)
def squareSource (σ : ℂ) (q t : ℝ) :=
  ((q:ℂ)*t)^2 * exp (-I*σ*q*t) / (q:ℂ)^(3/2:ℂ)

variable {q t e : ℝ} {v : ℂ} {K : Wave}

lemma light_taylor (z : ℂ) (h : z.re=0) :
    ‖(1+z)*exp (-z)-1‖ ≤ 3*‖z‖^2 := by
  rcases le_total ‖z‖ 1 with l|l
  · rw [mul_comm]; exact InIn.Taylor z l
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_exp,neg_re,h,neg_zero,Real.exp_zero,mul_one,norm_one]
  have a := norm_add_le (1:ℂ) z
  rw [norm_one] at a
  nlinarith

lemma square_ratio (hq : 0<q) :
    ‖(q:ℂ)^2/(q:ℂ)^(3/2:ℂ)‖ = q^((1:ℝ)/2) := by
  rw [norm_div,norm_pow,norm_real,Real.norm_of_nonneg hq.le,norm_cpow_eq_rpow_re_of_pos hq,
    ← Real.rpow_natCast,← Real.rpow_sub hq]
  norm_num

lemma source_expr (σ : ℂ) (hi : σ.im=0) (q t : ℝ) :
    ‖exp (-I*σ*q*t)‖ = 1 := by simp [norm_exp,hi]

lemma light_growth (σ : ℂ) (hσ : σ^2=1) (hq : 0<q) :
    Growth (lightSource σ q) 2 (3*q^((1:ℝ)/2)) := by
  have hi : σ.im=0 := by rcases sq_eq_one_iff.mp hσ with rfl|rfl <;> simp
  have h₁ : ‖σ‖=1 := by rcases sq_eq_one_iff.mp hσ with rfl|rfl <;> simp
  refine ⟨(show Continuous (lightSource σ q) by unfold lightSource;fun_prop).continuousOn,
    by positivity,fun x hx => ?_⟩
  rw [lightSource,norm_div,neg_mul,neg_mul,neg_mul]
  apply (div_le_div_of_nonneg_right
    (light_taylor (I*σ*q*x) (by simp [hi])) (norm_nonneg _)).trans
  rw [← square_ratio hq,norm_div,norm_pow,norm_mul,norm_mul,norm_mul,norm_I,h₁,
    norm_real,norm_real,Real.norm_of_nonpos (neg hx).le,Real.rpow_two]
  exact le_of_eq (by ring)

lemma square_growth (σ : ℂ) (hi : σ.im=0) (hq : 0<q) :
    Growth (squareSource σ q) 2 (q^((1:ℝ)/2)) := by
  refine ⟨(show Continuous (squareSource σ q) by unfold squareSource;fun_prop).continuousOn,
    by positivity,fun x hx => ?_⟩
  rw [squareSource,norm_div,norm_mul,source_expr σ hi,norm_pow,norm_mul,
    ← square_ratio hq,norm_div,norm_pow,norm_real,norm_real,Real.norm_of_nonpos (neg hx).le,
    Real.rpow_two]
  exact le_of_eq (by ring)

lemma lightSource_int (n : ℕ) (σ : ℂ) (hσ : σ^2=1) (hK : ∀ q, (K q).re=0)
    (hq : 0<q) (he : 0<e) :
    IntegrableOn (entry n 0 (freq K q e) (lightSource σ q)) (Iic (-1)) :=
  (light_growth σ hσ hq).integrable n _ (freq_pos hK q he)

lemma squareSource_int (n : ℕ) (σ : ℂ) (hi : σ.im=0) (hK : ∀ q, (K q).re=0)
    (hq : 0<q) (he : 0<e) :
    IntegrableOn (entry n 0 (freq K q e) (squareSource σ q)) (Iic (-1)) :=
  (square_growth σ hi hq).integrable n _ (freq_pos hK q he)

lemma light_diff (σ : ℂ) (hσ : σ^2=1) (q : ℝ) (_ht : t≤ -1) :
    HasDerivAt (lightSource σ q) (squareSource σ q t / (t:ℂ)) t := by
  have a := (dreal t).const_mul (I*σ*q)
  have b := (dreal t).const_mul (-I*σ*q)
  apply ((((a.const_add 1).mul b.cexp).sub_const 1).div_const ((q:ℂ)^(3/2:ℂ))).congr_deriv
  simp only [squareSource,div_right_comm _ _ (t:ℂ)]
  congr 1
  field_simp
  ring_nf
  rw [I_sq,hσ]
  ring

lemma root_zero : Tendsto (fun q : ℝ => q^((1:ℝ)/2)) pos0 (𝓝 0) := by
  simpa using ((Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)).tendsto

lemma light_point (σ : ℂ) (hσ : σ^2=1) (ht : t≤ -1) :
    Tendsto (fun q => lightSource σ q t) pos0 (𝓝 0) := by
  have a := (root_zero.const_mul 3).mul_const ((-t)^(2:ℝ))
  rw [mul_zero,zero_mul] at a
  exact squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin fun _ h =>
    (light_growth σ hσ (mem_Ioi.mp h)).bound _ ht) a
end MWZ.ExchangeAbel
