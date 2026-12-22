module
public import MWZ.ExchangeAbelHigh
/-! The derivative at the matching point is controlled by testing
against exp(t). No uniform derivative estimate is assumed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum

structure Forcing (z : ℂ) (F : ℝ → Wave) : Prop where
  int : ∀ (n : ℕ) (q : ℝ) (w : ℂ), 0<q → 0<w.re → IntegrableOn (entry n z w (F q)) (Iic (-1))
  one : Tendsto (fun q => moment 0 z 1 (F q)) pos0 (𝓝 0)
  waves : ∀ (n : ℕ) (K : Wave) (v : ℂ), (∀ q, (K q).re=0) → Tendsto K pos0 (𝓝 v) → v≠0 →
    Reads (fun q e => moment n z (freq K q e) (F q)) 0

variable {C : ℝ} {U V F : ℝ → Wave} {v z D : ℂ} {K : Wave}
variable (eq : ∀ q : ℝ, 0<q → Equation q D (U q) (V q) (F q))
     (h : Error U C) (f : Forcing z F)
include eq h f

theorem derivative :
    Tendsto (fun q => V q (-1)) pos0 (𝓝 0) := by
  have g : Tendsto (fun q => flux 0 z 1 (U q) (V q) (-1)) pos0 (𝓝 0) := by
    have r : Tendsto (fun q : ℝ => (q:ℂ)^2+(1:ℂ)^2) pos0 (𝓝 ((0:ℂ)^2+(1:ℂ)^2)) := by
      simpa only [ofReal_zero] using (((continuous_ofReal.tendsto 0).pow 2).add_const ((1:ℂ)^2)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have a := ((f.one.sub ((anchor h 0 z).const_mul (low 0 z D))).sub
      ((anchor h 1 z).const_mul (mid 0 z 1))).sub (r.mul (anchor h 2 z))
    simp only [mul_zero,sub_zero] at a
    apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact green (eq _ hq) (h.growth _ hq) one_pos (f.int _ q 1 hq one_pos)
  have j : pw 0 z 1 (-1) ≠ 0 := by simp [pw,Bulk.power]
  have a := ((g.mul_const ((↑(-1:ℝ):ℂ)^2)).div_const (pw 0 z 1 (-1))).add
    (((h.zero (-1) neg_one_lt_zero).const_mul ((↑(0:ℕ):ℂ)+z+1*↑(-1:ℝ))).div_const ↑(-1:ℝ))
  simp only [zero_mul,zero_div,mul_zero,add_zero] at a
  apply a.congr
  intro q
  rw [flux]
  field_simp
  ring

variable (hK : ∀ q, (K q).re=0) (k : Tendsto K pos0 (𝓝 v))
include k

theorem flux_reads (n : ℕ) :
    Reads (fun q e => flux n z (freq K q e) (U q) (V q) (-1)) 0 := by
  have n₀ := frozen (h.zero (-1) neg_one_lt_zero)
  have a := (frequency k).mul (const ↑(-1:ℝ))
  have b := (frozen (derivative eq h f)).sub
    ((((const ((n:ℂ)+z)).add a).mul n₀).div (const ↑(-1:ℝ)) (by norm_num))
  have d := (((const ((↑(-1:ℝ):ℂ)^n*Bulk.power z (-1))).mul a.exp).mul b).div
    (const ((↑(-1:ℝ):ℂ)^2)) (by norm_num)
  simp only [mul_zero,zero_div,sub_zero] at d
  exact d

include hK
theorem hierarchy (hz : z.re=0) (hv : v ≠ 0) (n : ℕ) :
    Reads (fun q e => moment n z (freq K q e) (U q)) 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact low_reads h hz (by decide) hK k
  | one => exact low_reads h hz (by decide) hK k
  | more n ha hb =>
    have a := (f.waves n K v hK k hv).sub ((const (low n z D)).mul ha)
    have b := ((const 2).mul (frequency k)).mul (const ((n:ℂ)+z-1))
    have y := (a.sub (b.mul hb)).sub (flux_reads eq h f k n)
    have w := y.div ((soften.pow 2).add ((frequency k).pow 2)) (by simp [hv])
    simp only [mul_zero,sub_zero,zero_div] at w
    apply w.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he
    have hw := freq_pos hK q (mem_Ioi.mp he)
    have j : (q:ℂ)^2+(freq K q e)^2 ≠ 0 := by
      have d : (q:ℂ)^2+(freq K q e)^2 =
          (freq K q e+I*q)*(freq K q e-I*q) := by ring_nf;rw [I_sq];ring
      rw [d]
      refine mul_ne_zero ?_ ?_ <;> intro t <;> apply hw.ne'
      · simpa using congrArg Complex.re t
      · simpa using congrArg Complex.re t
    rw [div_eq_iff j]
    have g := green (eq q hq) (h.growth q hq) hw (f.int n q _ hq hw)
    unfold mid at g
    linear_combination g

end MWZ.ExchangeAbel
