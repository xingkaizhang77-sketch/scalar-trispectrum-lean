module
public import Clock.Moments
/-! A late-time estimate from the massive equation itself.
Only the free equation on the real axis is used. No asymptotic
expansion, choice of vacuum or normalization of the modes is required. -/
open Complex Set
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

def momentum (u v : Wave) : Wave := fun x => x*v x - (3/2:ℂ)*u x
def omega2 (k m x : ℝ) := m^2 + (k*x)^2
def energy (k m : ℝ) (u v : Wave) (x : ℝ) :=
  (normSq (momentum u v x) + omega2 k m x * normSq (u x))/(-x)^3

private lemma ns_deriv {f : Wave} {x : ℝ} {v : ℂ} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => normSq (f t)) (2*((f x).re*v.re+(f x).im*v.im)) x := by
  have a : HasDerivAt (fun t => (f t).re) v.re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x h
  have b : HasDerivAt (fun t => (f t).im) v.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x h
  rw [show (fun t => normSq (f t)) = ((fun t => (f t).re)*(fun t => (f t).re) +
    (fun t => (f t).im)*(fun t => (f t).im)) by ext t; simp [normSq_apply]]
  apply ((a.mul a).add (b.mul b)).congr_deriv
  ring

variable {k m : ℝ} {u v : Wave}
private lemma evolve (h : Free k (Δ m) u v) {x : ℝ} (hx : x < 0) :
    HasDerivAt (momentum u v)
      ((3/2*momentum u v x-omega2 k m x*u x)/x) x := by
  apply (((dreal x).mul (h.dd x hx)).sub ((h.d x hx).const_mul (3/2:ℂ))).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne
  unfold momentum potential omega2 Δ ix
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem energy_deriv (h : Free k (Δ m) u v) {x : ℝ} (hx : x < 0) :
    HasDerivAt (energy k m u v) (-2*k^2*normSq (u x)/x^2) x := by
  have dh : HasDerivAt u ((momentum u v x+3/2*u x)/x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply (h.d x hx).congr_deriv
    unfold momentum
    field_simp
    ring
  have w : HasDerivAt (omega2 k m) (2*k^2*x) x := by
    apply ((((hasDerivAt_id' x).const_mul k).pow 2).const_add (m^2)).congr_deriv
    ring
  apply (((ns_deriv (evolve h hx)).add (w.mul (ns_deriv dh))).div
    ((hasDerivAt_id' x).neg.pow 3) (pow_ne_zero _ (neg_ne_zero.mpr hx.ne))).congr_deriv
  simp only [div_ofReal_re,div_ofReal_im,sub_re,sub_im,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,div_ofNat_re,div_ofNat_im,Pi.pow_apply,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,normSq_apply]
  norm_num
  have hne := hx.ne
  field_simp
  ring

theorem energy_antitone (h : Free k (Δ m) u v) :
    AntitoneOn (energy k m u v) (Iio 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iio _)
    (fun _ hx => (energy_deriv h hx).continuousAt.continuousWithinAt)
    (fun _ hx => (energy_deriv h (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(energy_deriv h (interior_subset hx)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_nonneg k]) (normSq_nonneg _)) (sq_nonneg x)

/-- Bounds on a mode and its logarithmic derivative, uniform up to the
future endpoint. The constant only needs one finite-time Cauchy datum. -/
def Controlled (a : ℝ) (f : Wave) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → x < 0 → ‖f x‖ ≤ C*Real.sqrt ((-x)^3)

def logDeriv (v : Wave) : Wave := fun x => x*v x

theorem free_control (h : Free k (Δ m) u v) (hm : m ≠ 0) (a : ℝ) :
    Controlled a u ∧ Controlled a (logDeriv v) := by
  let C := Real.sqrt (energy k m u v a)
  have e (x : ℝ) (ha : a ≤ x) (hx : x < 0) :
      ‖momentum u v x‖ ≤ C*Real.sqrt ((-x)^3) ∧
      ‖u x‖ ≤ C/|m| *Real.sqrt ((-x)^3) := by
    have d := energy_antitone h (ha.trans_lt hx) hx ha
    unfold energy at d
    have b := (div_le_iff₀ (pow_pos (neg_pos.mpr hx) _ : 0 < (-x)^3)).mp d
    have t := mul_nonneg (sq_nonneg (k*x)) (normSq_nonneg (u x))
    have mp := mul_nonneg (sq_nonneg m) (normSq_nonneg (u x))
    change normSq _ + _ * normSq _ ≤ energy k m u v a * _ at b
    unfold omega2 at b
    have a0 : 0 ≤ energy k m u v a := by
      have hneg := ha.trans_lt hx
      unfold energy omega2
      exact div_nonneg (add_nonneg (normSq_nonneg _) (mul_nonneg
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (normSq_nonneg _))) (pow_pos (neg_pos.mpr hneg) _).le
    unfold C
    rw [← Real.sqrt_mul a0, div_mul_eq_mul_div, ← Real.sqrt_mul a0,
      le_div_iff₀ (abs_pos.mpr hm)]
    constructor
    · apply Real.le_sqrt_of_sq_le
      rw [Complex.sq_norm]
      linarith
    · apply Real.le_sqrt_of_sq_le
      rw [mul_pow,sq_abs,Complex.sq_norm]
      nlinarith [normSq_nonneg (momentum u v x)]
  refine ⟨⟨C/|m|,by unfold C; positivity,fun x ha hx => (e x ha hx).2⟩,
    C+3/2*(C/|m|),by unfold C; positivity,?_⟩
  intro x ha hx
  rw [show logDeriv v x = momentum u v x + (3/2:ℂ)*u x by simp [logDeriv,momentum]]
  apply (norm_add_le _ _).trans
  rw [norm_mul,add_mul,mul_assoc (3/2:ℝ)]
  norm_num
  exact add_le_add (e x ha hx).1 (mul_le_mul_of_nonneg_left (e x ha hx).2 (by norm_num))

end Clock.Bulk
