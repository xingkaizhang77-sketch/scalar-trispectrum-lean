module
public import MWZ.SpectrumGrowth
/-! The omitted region is exponentially small, even allowing the
conformal measure to diverge like x^(-3n) at late time. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Span
variable {n : ℕ} {x e : ℝ} {F : Times n → ℂ}

def weighted (e : ℝ) (F : Times n → ℂ) (y : Times n) := damping e ‖y‖ * F y
def full (F : Times n → ℂ) (e x : ℝ) :=
   ∫ y, weighted e F y ∂Window.base (past (-x)) n

lemma on_window (g : ∀ w, ContinuousOn F (box w n)) (w : Cutoffs) (e : ℝ) :
    Integrable (weighted e F) (Window.base (window w) n) :=
  on_box ((show Continuous (fun y : Times n => damping e ‖y‖) by unfold damping;fun_prop).continuousOn.mul
    (g w))

lemma integrable (g : ∀ w, ContinuousOn F (box w n)) (u : Uniform F)
    (he : 0<e) (hx : 0<x) :
    Integrable (weighted e F) (Window.base (past (-x)) n) := by
  have := total (neg_lt_zero.mpr hx)
  let w := finite hx
  let G (h : ℝ) := (box (back w h) n).indicator (weighted e F)
  have j (h : ℝ) : Integrable (G h) (Window.base (past (-x)) n) :=
    slice w h (on_window g _ e)
  obtain ⟨C,c,v⟩ := dominate he (u.growth (neg_lt_zero.mpr hx))
  apply (integrable_const C).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (fun h => (j h).aestronglyMeasurable)
    filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
    exact tendsto_const_nhds.congr' ((enters w y hy).mono fun h z =>
      (indicator_of_mem z _).symm)
  · filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (big y))).trans (v y hy)

lemma decay (u : Uniform F) (he : 0<e) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ hx : 0<x, ∀ y ∈ region (-x) n,
      y ∉ box (finite hx) n → ‖weighted e F y‖ ≤ C*x^j := by
  obtain ⟨K,d,k,t⟩ := u
  obtain ⟨D,m,r⟩ := survivor (n := n) he (d+j)
  refine ⟨K*D,by positivity,fun x hx y hy z => ?_⟩
  have h := lt_of_not_ge (mt (gate hx hy (inv_pos.mpr hx)).mp z)
  have a : 1 ≤ rad y*x := by
    rw [← div_le_iff₀ hx,one_div]
    exact h.le.trans (le_add_of_nonneg_left one_pos.le)
  have b := pos y
  rw [weighted,norm_mul]
  apply (mul_le_mul_of_nonneg_left (t y _ (neg_lt_zero.mpr hx) hy) (norm_nonneg _)).trans
  apply (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := j) a)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (r y) k)
    (pow_nonneg hx.le j))
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

theorem difference (g : ∀ w, ContinuousOn F (box w n)) (u : Uniform F)
    (he : 0<e) :
    ∃ C : ℝ, ∀ x : ℝ, ∀ hx : 0<x,
      ‖integral (weighted e F) (finite hx) - full F e x‖ ≤ C*x := by
  obtain ⟨C,c,v⟩ := decay u he (3*n+1)
  refine ⟨C/3^n,fun x hx => ?_⟩
  have := total (neg_lt_zero.mpr hx)
  let H := weighted e F
  let μ := Window.base (past (-x)) n
  have j : IntegrableOn H (box (finite hx) n) μ := by
    unfold IntegrableOn μ
    change Integrable H ((Window.base (past (finite hx).b) n).restrict (box (finite hx) n))
    rw [Span.cut]
    exact on_window g _ _
  have k : integral H (finite hx) = ∫ y, (box (finite hx) n).indicator H y ∂μ := by
    rw [integral_indicator (box_ms _)]
    exact congrArg (fun m => ∫ y, H y ∂m) (Span.cut (finite hx)).symm
  rw [k,full,← integral_sub (j.integrable_indicator (box_ms _)) (integrable g u he hx),
    ← mass hx n C]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
  by_cases a : y ∈ box (finite hx) n
  · rw [indicator_of_mem a]
    change ‖H y - H y‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  · rw [indicator_of_notMem a,zero_sub,norm_neg]
    exact v x hx y hy a
end MWZ.Spectrum
