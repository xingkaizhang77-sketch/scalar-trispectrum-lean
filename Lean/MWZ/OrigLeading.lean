module
public import MWZ.OrigRatios

/-! Scale λ=Lx, μ=Mx with L>M>0. The relative integrals have
separate complex limits. No division by c, χ₀, or a cosine. -/
open Complex Filter Clock
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

private theorem ratio (L b : ℝ) (h : b ≠ 0) :
    Tendsto (fun x : ℝ => (↑(L*x):ℂ)/Δ (b*x)) atTop (𝓝 ((L:ℂ)/ix b)) := by
  have n : ix b ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr h) I_ne_zero
  have j : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto _).comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have g : Tendsto (fun x : ℝ => 3/2*(x:ℂ)⁻¹+ix b) atTop (𝓝 (ix b)) := by
    simpa using (j.const_mul (3/2)).add_const (ix b)
  apply ((tendsto_const_nhds (x := (L:ℂ))).div g n).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have nx := ofReal_ne_zero.mpr hx.ne'
  have e : Δ (b*x) = (3/2*(x:ℂ)⁻¹+ix b)*x := by
    unfold Δ ix
    rw [ofReal_mul]
    field_simp
  rw [ofReal_mul,e,mul_div_mul_right _ _ nx]
  rfl

theorem leading (c : ℝ) {L M : ℝ} (hl : M < L) (hm : 0 < M) :
    Tendsto (fun x : ℝ => weights c (L*x) (M*x)) atTop
      (𝓝 ((Complex.ofReal (2*L/M)),(Complex.ofReal (-2*c*L^2/(M*(L-M)))))) := by
  have a := ratio L (-M) (neg_ne_zero.mpr hm.ne')
  have b := ratio L (L-M) (sub_pos.mpr hl).ne'
  have e₁ : (-2*I)*((L:ℂ)/ix (-M)) = (Complex.ofReal (2*L/M)) := by
    have n := ofReal_ne_zero.mpr hm.ne'
    simp only [ix,ofReal_neg,ofReal_div,ofReal_mul,ofReal_ofNat]
    field_simp
  have e₂ : (-2*(c:ℂ))*((L:ℂ)/ix (-M))*((L:ℂ)/ix (L-M)) =
      (Complex.ofReal (-2*c*L^2/(M*(L-M)))) := by
    have n := ofReal_ne_zero.mpr hm.ne'
    have d : (L:ℂ)-M ≠ 0 := by exact_mod_cast (sub_pos.mpr hl).ne'
    push_cast
    unfold ix
    rw [ofReal_neg,ofReal_sub]
    field_simp
    simp only [I_sq]
    ring
  rw [← e₁,← e₂]
  apply ((a.const_mul (-2*I)).prodMk_nhds ((a.const_mul (-2*(c:ℂ))).mul b)).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : Δ ((L-M)*x) = Δ (-(M*x)) + ix (L*x) := by
    simp only [Δ,ix,ofReal_mul,ofReal_sub,ofReal_neg]
    ring
  rw [weights_eq _ _ (mul_pos (hm.trans hl) hx).ne' (mul_pos hm hx),neg_mul,e]
  simp only [div_eq_mul_inv,mul_inv_rev]
  apply Prod.ext <;> dsimp only <;> ring_nf

def sumAt (c L M x : ℝ) :=
  let a : ℂ := ↑(Clock.original (1-c) L M)
  let w := weights c (L*x) (M*x)
  a^2 + 2*a*(a*(w.1+w.2)) + (a*(w.1+w.2))^2

/-- Sum the three original diagram classes with the leading direct
normalization. The direct scale is an input to this comparison. -/
theorem summed (c : ℝ) {L M : ℝ} (hl : M < L) (hm : 0 < M) :
    Tendsto (sumAt c L M) atTop (𝓝 (↑((amplitude (1-c) L M)^2):ℂ)) := by
  have t := leading c hl hm
  rw [nhds_prod_eq] at t
  have j := t.fst.add t.snd
  have eq : (Complex.ofReal (2*L/M))+(Complex.ofReal (-2*c*L^2/(M*(L-M)))) =
      (↑(Clock.insertion (1-c) L M):ℂ) := by
    unfold Clock.insertion
    push_cast
    ring
  rw [eq] at j
  have k := j.const_mul (↑(Clock.original (1-c) L M):ℂ)
  rw [← (both_bases (1-c) hl hm).2.1]
  unfold graphs
  push_cast
  exact ((k.const_mul (2*(↑(Clock.original (1-c) L M):ℂ))).const_add _).add (k.pow 2)

end MWZ.Original.Bridge
