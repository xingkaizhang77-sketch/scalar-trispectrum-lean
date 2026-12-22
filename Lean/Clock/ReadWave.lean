module
public import Clock.Signed
public import Clock.MomentumWave
public import Clock.CollapsedWave
public import Clock.WaveMatch

/-! Compare real functions of the momenta. Take the real part only after
adding all diagrams with their phases. No lower bound on the signal is needed. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- C includes both charge orientations. -/
def orientations (C : ℝ) (F : Reg) : Reg :=
  fun e a => (C:ℂ) / 2 * (F e a + conj (F e a))

/-- Regulator limits at every n > 0, followed by an absolute error test
at the resonant scale. The comparison function can oscillate indefinitely. -/
def Tracks (p : ℕ) (F : ℝ → Reg) (target : ℝ → ℝ) : Prop :=
  ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → Evaluates (F n) (A n)) ∧
    Tendsto (fun n => n^p * (A n - target n)) atTop (𝓝 0)

lemma Tracks.congr {p : ℕ} {F G : ℝ → Reg} {v : ℝ → ℝ} (h : Tracks p F v)
    (e : ∀ n : ℝ, 0 < n → F n = G n) : Tracks p G v := by
  obtain ⟨A,hA,hv⟩ := h
  exact ⟨A,fun n hn => (e n hn) ▸ hA n hn,hv⟩

/-- Any scan of the angle has the same error bound, since the remaining
rotation has modulus one. The complex limit fixes the sign at every phase. -/
lemma rotate_error {Z : Wave} {D : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => Z n / BD.turn (D n)) atTop (𝓝 (a:ℂ))) (θ : ℝ → ℝ) :
    Tendsto (fun n => (Z n * Complex.exp (-ix (θ n))).re - a * Real.cos (θ n-D n))
      atTop (𝓝 0) := by
  have g := h.sub_const (a:ℂ)
  rw [sub_self] at g
  have e : Tendsto (fun n => (Z n / BD.turn (D n) - a) * BD.turn (D n-θ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul,BD.turn_norm,mul_one] using tendsto_zero_iff_norm_tendsto_zero.mp g
  have k := (Complex.continuous_re.tendsto 0).comp e
  rw [zero_re] at k
  apply k.congr
  intro n
  rw [Function.comp_apply]
  rw [sub_mul,BD.turn_sub,div_mul_div_cancel₀ (BD.turn_ne _),sub_re,
        ← BD.turn_sub,Complex.exp_neg,div_eq_mul_inv,mul_re (a:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero,
        show (BD.turn (D n-θ n)).re = Real.cos (θ n-D n) by
          rw [← Real.cos_neg,neg_sub]; simp [BD.turn,ix,Complex.exp_re]]
  rfl

lemma track_external {p : ℕ} {F : ℝ → Reg} {Z : Wave} {a P l m C : ℝ} {v : ℝ → ℝ}
    (ev : ∀ n : ℝ, 0 < n → Evaluates (F n) (↑(P^(-(3/2:ℝ))) *
      (Z n * Complex.exp (-ix ((n*l-n*m)*Real.log P)))))
    (lim : Tendsto (fun n : ℝ => (n:ℂ)^p * Z n / BD.turn (δ (n*l) (n*m))) atTop (𝓝 (a:ℂ)))
    (eq : ∀ n : ℝ, 0 < n → v n = C / n^p * (P^(-(3/2:ℝ)) *
      (a * Real.cos ((n*l-n*m)*Real.log P - δ (n*l) (n*m))))) :
    Tracks p (fun n => orientations C (F n)) v := by
  let θ := fun n : ℝ => (n*l-n*m)*Real.log P
  let Y := fun n => Z n * Complex.exp (-ix (θ n))
  let b := P^(-(3/2:ℝ))
  refine ⟨fun n => C * (b * (Y n).re),?_,?_⟩
  · intro n hn
    have e := ev n hn
    convert (e.add e.bar).scale ((C:ℂ)/2) using 1
    · rfl
    change (↑(C * (b * (Y n).re)):ℂ) = (C:ℂ)/2 * (↑b * Y n + conj (↑b * Y n))
    rw [Complex.add_conj,mul_re (b:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero,ofReal_mul,ofReal_mul,ofReal_mul,ofReal_ofNat,ofReal_mul]
    ring
  · have e := (rotate_error (Z := fun n => (n:ℂ)^p * Z n) lim θ).const_mul (C*b)
    rw [mul_zero] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [eq n hn,mul_assoc ((↑n:ℂ)^p),← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    unfold Y θ b
    field_simp

/-- The ordered collapsed projection also takes its dilation limit at fixed n. -/
def LocalTracks (F : ℝ → ℝ → Reg) (target : ℝ → ℝ) : Prop :=
  ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → ∃ f : Wave,
    (∀ h : ℝ, 0 < h → Evaluates (F n h) (f h)) ∧
    Tendsto f (𝓝[>] 0) (𝓝 (A n:ℂ))) ∧
    Tendsto (fun n => n * (A n - target n)) atTop (𝓝 0)
end Clock.Paper
