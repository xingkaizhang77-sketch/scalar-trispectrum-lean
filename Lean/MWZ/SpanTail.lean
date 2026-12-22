module
public import MWZ.SpanAbel
public import MWZ.SpanWeights
/-! Quantitative control of the discarded past. For the coefficient
of h^3, ordinary convergence alone would give too weak an error. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split
variable (w : Cutoffs) {n : ℕ} {h : ℝ} {F : Times n → ℂ}

def back (w : Cutoffs) (h : ℝ) : Cutoffs :=
  if hh : 0<h then stretchBack w hh else w

lemma past_eq : (back w h).b = w.b := by
  unfold back
  split <;> rfl

lemma crop (F : Times n → ℂ) (h : ℝ) :
    (∫ y, (box (back w h) n).indicator F y ∂Window.base (past w.b) n) =
    ∫ y, F y ∂Window.base (window (back w h)) n := by
  rw [integral_indicator (box_ms _),← cut, past_eq]

lemma slice (h : ℝ) (g : Integrable F (Window.base (window (back w h)) n)) :
    Integrable ((box (back w h) n).indicator F) (Window.base (past w.b) n) := by
  rw [← cut,past_eq] at g
  exact IntegrableOn.integrable_indicator g (box_ms _)

lemma enters (y : Times n) (hy : y ∈ region w.b n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), y ∈ box (back w h) n := by
  filter_upwards [self_mem_nhdsWithin,include_at w y hy] with h hh v
  rw [back,dite_eq_left (mem_Ioi.mp hh)]
  exact v hh

lemma zone (hh : 0<h) (u : h ≤ 1) (y : Times n) (hy : y ∈ region w.b n)
    (z : y ∉ box (back w h) n) :
    ‖((h:ℂ)^(3/2:ℂ))⁻¹‖ ≤ (rad y)^2/(-w.a)^2 := by
  rw [back,dite_eq_left hh] at z
  have l := large w hh y hy z
  have t : 1 ≤ h⁻¹ := one_le_inv₀ hh |>.mpr u
  rw [norm_inv,norm_cpow_eq_rpow_re_of_pos hh,← Real.inv_rpow hh.le,← div_pow]
  apply le_trans _ (pow_le_pow_left₀ (inv_nonneg.mpr hh.le) (l.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left one_pos.le) (neg_pos.mpr w.ha).le)) 2)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le t (by norm_num)

theorem tail (g : ∀ h, Integrable F (Window.base (window (back w h)) n))
    {C : ℝ} (c : 0 ≤ C) (v : ∀ y ∈ region w.b n, ‖F y‖*rad y^2 ≤ C) :
    Tendsto (fun h : ℝ => ((∫ y, F y ∂Window.base (window (back w h)) n) -
      ∫ y, F y ∂Window.base (past w.b) n) / (h:ℂ)^(3/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := total w.hb
  let μ := Window.base (past w.b) n
  let G (h : ℝ) := (box (back w h) n).indicator F
  have j (h : ℝ) : Integrable (G h) μ := slice w h (g h)
  have i : Integrable F μ := by
    apply (integrable_const C).mono'
    · apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (fun h => (j h).aestronglyMeasurable)
      filter_upwards [supp _ w.hb] with y hy
      exact tendsto_const_nhds.congr' ((enters w y hy).mono fun h u =>
        (indicator_of_mem u F).symm)
    · filter_upwards [supp _ w.hb] with y hy
      exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (big y))).trans (v y hy)
  let Z (h : ℝ) (y : Times n) := (G h y - F y) * ((h:ℂ)^(3/2:ℂ))⁻¹
  have e (h : ℝ) : (∫ y, Z h y ∂μ) =
      ((∫ y, F y ∂Window.base (window (back w h)) n) -
      ∫ y, F y ∂Window.base (past w.b) n) / (h:ℂ)^(3/2:ℂ) := by
    unfold Z
    rw [integral_mul_const,integral_sub (j h) i]
    unfold G μ
    rw [crop,div_eq_mul_inv _ ((h:ℂ)^(3/2:ℂ))]
  simp_rw [← e]
  have t : (0:ℂ) = ∫ _y, (0:ℂ) ∂μ := by simp
  conv_rhs => rw [t]
  have z := neg_pos.mpr w.ha
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_const (C/(-w.a)^2)) ?_
  · exact .of_forall fun h => (((j h).sub i).mul_const _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with h hh
    filter_upwards [supp _ w.hb] with y hy
    by_cases u : y ∈ box (back w h) n
    · simp only [Z,G,indicator_of_mem u,sub_self,zero_mul,norm_zero]
      positivity
    · unfold Z G
      rw [indicator_of_notMem u,zero_sub,norm_mul,norm_neg]
      exact (mul_le_mul_of_nonneg_left (zone w hh.1 hh.2.le y hy u) (norm_nonneg _)).trans
        (by rw [← mul_div_assoc];exact div_le_div_of_nonneg_right (v y hy) (sq_nonneg _))
  · filter_upwards [supp _ w.hb] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [enters w y hy] with h hh
    simp [Z,G,hh]
end MWZ.Span
