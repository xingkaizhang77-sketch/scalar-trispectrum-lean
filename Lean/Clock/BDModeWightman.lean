module
public import Clock.BDModeWindow
public import Clock.Wightman
/-! The four powers of the soft contraction. The argument order in
(3.10) is D₊₋(η₁,η₂) = h(η₂) conj(h(η₁)). -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

def localPart (m x y : ℝ) : ℂ :=
  thermal m * ((↑(y/x):ℂ)^ix m + (decay m:ℂ)^2 * (↑(x/y):ℂ)^ix m)

def nonlocalPart (k m x y : ℝ) : ℂ :=
  let p := Gamma (-ix m)/Gamma (ix m) * (↑(k^2*x*y/4:ℝ):ℂ)^ix m
  (decay m:ℂ)*thermal m*(p+conj p)

def splitKernel (k m x y : ℝ) :=
  (↑(x*y):ℂ)^(3/2:ℂ)*(localPart m x y + nonlocalPart k m x y)

private lemma real_conj {z : ℂ} {x : ℝ} (hx : 0 < x) :
    conj ((x:ℂ)^z) = (x:ℂ)^(conj z) := by
  rw [cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hx.le,Real.pi_ne_zero.symm]),conj_ofReal]

private lemma reduced {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    leading m b * conj (leading m a) =
    thermal m * ((↑(b/a):ℂ)^ix m + (decay m:ℂ)^2 * (↑(a/b):ℂ)^ix m) +
      (decay m:ℂ)*thermal m*
        (relativePhase m * (↑(a*b):ℂ)^ix m + conj (relativePhase m * (↑(a*b):ℂ)^ix m)) := by
  have c := coherence m hm
  have d := congrArg conj c
  simp only [map_mul,starRingEnd_self_apply,conj_ofReal] at d
  have j (y : ℝ) : late y * conj (late y) = (normSq (late y):ℂ) := mul_conj _
  have r : conj (ix m) = -ix m := by simp [ix]
  rw [leading,leading,map_add,map_mul,map_mul,real_conj ha,real_conj ha,
    ofReal_mul,mul_cpow_ofReal_nonneg ha.le hb.le,ofReal_div,ofReal_div,
    div_cpow_ofReal_nonneg hb.le ha.le,div_cpow_ofReal_nonneg ha.le hb.le,
    map_mul,map_mul,real_conj ha,real_conj hb]
  simp only [show ix (-m) = -ix m by simp [ix],map_neg,r,neg_neg,cpow_neg,div_eq_mul_inv]
  have t := j m
  have u := j (-m)
  rw [late_low,late_norm m hm,ofReal_mul,ofReal_pow] at u
  rw [late_norm m hm] at t
  rw [ofReal_mul] at c d
  linear_combination (b:ℂ)^ix m*((a:ℂ)^ix m)⁻¹*t + (a:ℂ)^ix m*((b:ℂ)^ix m)⁻¹*u +
    (a:ℂ)^ix m*(b:ℂ)^ix m*c + ((a:ℂ)^ix m)⁻¹*((b:ℂ)^ix m)⁻¹*d

private lemma phase {k m x y : ℝ} (hk : 0 < k) (hx : x < 0) (hy : y < 0) :
    relativePhase m * (↑((-k*x)*(-k*y)):ℂ)^ix m =
      Gamma (-ix m)/Gamma (ix m) * (↑(k^2*x*y/4:ℝ):ℂ)^ix m := by
  have p : 0 < k^2*x*y := by rw [mul_assoc];exact mul_pos (sq_pos_of_pos hk) (mul_pos_of_neg_of_neg hx hy)
  rw [relativePhase,show -k*x*(-k*y) = k^2*x*y by ring,ofReal_div,
    div_cpow_ofReal_nonneg p.le (by norm_num), show (4:ℝ) = 2*2 by norm_num,
    ofReal_mul 2 2, mul_cpow_ofReal_nonneg zero_le_two zero_le_two,ofReal_ofNat,
    show -2*ix m = -(ix m + ix m) by ring,cpow_neg,cpow_add _ _ (by norm_num)]
  ring

/-- (3.10) as a pointwise identity for the kernel on the right-hand
side of the two integral estimates. -/
theorem split {k m x y : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : x < 0) (hy : y < 0) :
    contraction (approxMode k m) (y,x) = splitKernel k m x y := by
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx
  have q := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy
  have d : conj (3/2:ℂ) = 3/2 := by simp [map_ofNat]
  have e : -k*y/(-k*x) = y/x := by field_simp
  have f : -k*x/(-k*y) = x/y := by field_simp
  simp only [contraction,approxMode,map_mul,Bulk.power,real_conj (neg_pos.mpr hx),d]
  rw [mul_mul_mul_comm,reduced hm p q,phase hk hx hy,e,f,
    ← mul_cpow_ofReal_nonneg (neg_pos.mpr hy).le (neg_pos.mpr hx).le,← ofReal_mul,
    show -y * -x = x*y by ring]
  rfl

/-- Integrated (3.10). The variable pair is ordered as (η₂,η₁), so the
arguments of D₊₋ are interchanged in the explicit right-hand integral. -/
theorem integrated_split {m : ℝ} (hm : 0 < m)
    {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (momentWeight w) μ)
    {u du : ℝ → Wave} (hf : ∀ k : ℝ, 0 < k → InIn.Free k (Δ m) (u k) (du k))
    (hp : ∀ k : ℝ, 0 < k → Tendsto (fun x : ℝ => u k x/x * exp (ix k*x))
      atBot (𝓝 (Bulk.incomingNorm k))) :
    Tendsto (fun k : ℝ =>
      (∫ t, w t * (u k t.1 * conj (u k t.2)) ∂μ) -
      (∫ t, w t * splitKernel k m t.2 t.1 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
  apply (halfline_error hm.ne' hμ hw hi hf hp).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  apply congrArg (_ - ·)
  exact integral_congr_ae (hμ.mono fun t ht => congrArg (w t * ·) (split hk hm ht.2 ht.1))

end Clock.BD.Schlafli
