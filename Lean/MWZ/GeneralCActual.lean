module
public import MWZ.ExchangeSqueezedPathCombined

/-! Compare the measured squeezed signal with (C.7) at the actual pair of
hard magnitudes. The soft phase is kept as a bounded multiplier. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralC
open MWZ.Window MWZ.Spectrum MWZ.ExchangeGradient MWZ.ExchangeSqueezed
private lemma small_prod {f g : ℝ → ℝ} (hf : Tendsto f pos0 (𝓝 0)) (hg : ∀ n, |g n| ≤ 1) :
    Tendsto (fun n => f n*g n) pos0 (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero (fun _ => abs_nonneg _) _ ((tendsto_zero_iff_abs_tendsto_zero _).mp hf)
  intro n
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg n)

private def relative (p : Model) (x y : ℝ) :=
  (p.α^2*(x+y)^3)/(2*p.Λ^3*(x*y)^3) * (x+y)^(-(3/2:ℝ))

private def oscillation (p : Model) (x y w : ℝ) (A : ℂ) (q : ℝ) :=
  relative p x y * ‖A‖ * Real.cos ((w*Real.log (x+y) - A.arg) - w*Real.log q)

private def mixedCoef (p : Model) (v : ℝ) :=
  TeX.squeezedCoefficient p.c (BD.g p.l p.m v) (TeX.finiteVertex p.c p.l (Δ v))
    (↑(p.l+v:ℝ)) (J (p.l+v))

private lemma formula (p : Model) {x y q : ℝ} (hx : 0<x) (hy : 0<y) (hq : 0<q) :
    q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m x y q =
    oscillation p x y (p.l-p.m) (mixedCoef p (-p.m)) q +
    oscillation p x y (p.l+p.m) (mixedCoef p p.m) q := by
  have hh := add_pos hx hy
  have k : (q^(3/2:ℝ))^2 = q^3 := by
    rw [sq,← Real.rpow_add hq,show (3/2:ℝ)+3/2 = (3:ℕ) by norm_num,Real.rpow_natCast]
  have b (w a : ℝ) : w * Real.log ((x+y)/q) - a =
      w * Real.log (x+y) - a - w * Real.log q := by
    rw [Real.log_div hh.ne' hq.ne']
    ring
  simp only [TeX.squeezedFinite,oscillation,relative,mixedCoef,b,Real.div_rpow hh.le hq.le,
    Real.rpow_neg hq.le,div_inv_eq_mul,mul_pow]
  rw [← k]
  have u : q^(3/2:ℝ) ≠ 0 := by positivity
  have h := p.scale_pos
  field_simp

private lemma single {R : ℝ} {x y : ℝ → ℝ} (p : Model) (hR : 0<R)
    (hx : Tendsto x pos0 (𝓝 R)) (hy : Tendsto y pos0 (𝓝 R)) (w : ℝ) (A : ℂ) :
    Tendsto (fun q => oscillation p (x q) (y q) w A q - oscillation p R R w A q)
      pos0 (𝓝 0) := by
  have hΛ := p.scale_pos
  have r := add_pos hR hR
  have t := (((hx.add hy).log r.ne').const_mul w).sub_const A.arg
  have z := (((((hx.add hy).pow 3).const_mul (p.α^2)).div
    (((hx.mul hy).pow 3).const_mul (2*p.Λ^3)) (by positivity)).mul
      ((hx.add hy).rpow_const (p:= -(3/2:ℝ)) (Or.inl r.ne'))).mul_const ‖A‖
  have f := tendsto_iff_norm_sub_tendsto_zero.mp (z.mul (Real.continuous_cos.continuousAt.tendsto.comp t))
  have g := tendsto_iff_norm_sub_tendsto_zero.mp (z.mul (Real.continuous_sin.continuousAt.tendsto.comp t))
  have f := tendsto_zero_iff_norm_tendsto_zero.mpr f
  have g := tendsto_zero_iff_norm_tendsto_zero.mpr g
  have a := small_prod f (fun q => Real.abs_cos_le_one (w*Real.log q))
  have b := small_prod g (fun q => Real.abs_sin_le_one (w*Real.log q))
  have c := a.add b
  rw [zero_add] at c
  apply c.congr
  intro q
  simp only [oscillation,relative,Real.cos_sub,Pi.div_apply, Function.comp_apply]
  ring

theorem varying {p : Model} {R : ℝ} {i j s : ℝ → Vec} (hR : 0<R) (m : Moving R i j s)
    (t : ExchangeGradient.Combined p p.BG i j s (integratedU p p.BG i j s) R) :
    Tendsto (fun q => sumC p p.BG i j s (integratedU p p.BG i j s) q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0) := by
  have a := single p hR m.scale m.swap.scale (p.l-p.m) (mixedCoef p (-p.m))
  have b := single p hR m.scale m.swap.scale (p.l+p.m) (mixedCoef p p.m)
  have c := t.2.sub (continuous_ofReal.continuousAt.tendsto.comp (a.add b))
  rw [zero_add,ofReal_zero,sub_zero] at c
  apply c.congr'
  filter_upwards [m.scale.eventually (lt_mem_nhds hR), m.swap.scale.eventually (lt_mem_nhds hR),
    self_mem_nhdsWithin] with q hi hj hq
  rw [formula p hR hR hq, formula p hi hj hq]
  simp only [Function.comp_apply,ofReal_sub,ofReal_add]
  abel

end MWZ.GeneralC
end
