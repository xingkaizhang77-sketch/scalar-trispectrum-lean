module
public import Clock.Waveforms

/-! The homogeneous transients in the forced background equation (2.7).
At positive μ the two eigenvalues are distinct. Their real parts select
the bounded past solution and make it the late-time attractor. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock
namespace Background

lemma particular (α l m t : ℝ) :
    HasDerivAt (driven α l m) (ix l * driven α l m t) t ∧
    HasDerivAt (fun r => ix l * driven α l m r)
      ((α:ℂ)*exp (ix l*t) - 3*(ix l * driven α l m t) -
        ((m:ℂ)^2+9/4)*driven α l m t) t := by
  have h : HasDerivAt (driven α l m) (ix l * driven α l m t) t := by
    apply (((dreal t).const_mul (ix l)).cexp.mul_const (χ α l m)).congr_deriv
    unfold driven
    ring
  refine ⟨h,?_⟩
  apply (h.const_mul (ix l)).congr_deriv
  rw [← mul_assoc, ← pow_two, phase_sq]
  have eq : ((m:ℂ)^2+9/4-l^2+3*ix l) * χ α l m = α :=
    mul_div_cancel₀ _ (bg_ne l m)
  unfold driven
  linear_combination exp (ix l*t) * eq

lemma roots (m : ℝ) :
    Δ m + Δ (-m) = 3 ∧ Δ m * Δ (-m) = (m:ℂ)^2+9/4 := by
  have h : ix (-m) = -ix m := by simp [ix]
  simp only [Δ,h]
  exact ⟨by ring,by linear_combination -(phase_sq m)⟩

lemma gap {m : ℝ} (hm : 0 < m) : Δ (-m) - Δ m ≠ 0 := by
  apply ne_of_apply_ne im
  simp [Δ,ix]
  linarith

def mode (A r : ℂ) (t : ℝ) := A * exp (-r * t)

lemma mode_deriv (A r : ℂ) (t : ℝ) :
    HasDerivAt (mode A r) (-r * mode A r t) t := by
  apply (((dreal t).const_mul (-r)).cexp.const_mul A).congr_deriv
  unfold mode
  ring

lemma mode_decay (A : ℂ) (m : ℝ) : Tendsto (mode A (Δ m)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => exp (-Δ m * t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show (-Δ m).re < 0 by norm_num [Δ,ix]))
  have d := h.const_mul A
  rw [mul_zero] at d
  exact d

lemma split (x y : ℂ) {m : ℝ} (hm : 0 < m) :
    ∃ A B, A + B = x ∧ -Δ m * A + -Δ (-m) * B = y := by
  have hn := gap hm
  refine ⟨(y + Δ (-m) * x)/(Δ (-m)-Δ m),-(y + Δ m * x)/(Δ (-m)-Δ m),?_,?_⟩
  all_goals field_simp; ring

variable {f v : Wave} {m : ℝ}

lemma conserved (h : ∀ t, HasDerivAt f (v t) t)
    (j : ∀ t, HasDerivAt v (-3*v t - ((m:ℂ)^2+9/4)*f t) t)
    (r s : ℂ) (hs : r+s = 3) (hp : r*s = (m:ℂ)^2+9/4) (t : ℝ) :
    exp (r*t) * (v t + s*f t) = v 0 + s*f 0 := by
  let J := fun t : ℝ => exp (r*t) * (v t + s*f t)
  have g (x : ℝ) : HasDerivAt J 0 x := by
    apply (((dreal x).const_mul r).cexp.mul ((j x).add ((h x).const_mul s))).congr_deriv
    simp only [Pi.add_apply]
    linear_combination exp (r*x)*v x * hs + exp (r*x)*f x * hp
  simpa [J] using is_const_of_deriv_eq_zero (fun x => (g x).differentiableAt)
    (fun x => (g x).deriv) t 0

lemma homogeneous (hm : 0 < m) (h : ∀ t, HasDerivAt f (v t) t)
    (j : ∀ t, HasDerivAt v (-3*v t - ((m:ℂ)^2+9/4)*f t) t) :
    ∃ A B : ℂ, ∀ t : ℝ, f t = mode A (Δ m) t + mode B (Δ (-m)) t := by
  obtain ⟨u,w⟩ := roots m
  obtain ⟨A,B,hx,hy⟩ := split (f 0) (v 0) hm
  refine ⟨A,B,fun t => ?_⟩
  have e (r s : ℂ) (a : r+s = 3) (b : r*s = (m:ℂ)^2+9/4) :
      v t + s*f t = exp (-r*t)*(v 0 + s*f 0) := by
    rw [← conserved h j r s a b t, neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_ne_zero _)]
  have ea := e _ _ u w
  have eb := e (Δ (-m)) (Δ m) ((add_comm _ _).trans u) ((mul_comm _ _).trans w)
  rw [← hx,← hy] at ea eb
  apply mul_left_cancel₀ (gap hm)
  unfold mode
  linear_combination ea - eb

lemma vanish (hm : 0 < m) (h : ∀ t, HasDerivAt f (v t) t)
    (j : ∀ t, HasDerivAt v (-3*v t - ((m:ℂ)^2+9/4)*f t) t)
    (b : ∃ C : ℝ, ∀ t : ℝ, t ≤ 0 → ‖f t‖ ≤ C ∧ ‖v t‖ ≤ C) (t : ℝ) : f t = 0 := by
  obtain ⟨C,bc⟩ := b
  have e (p : ℝ) (s : ℂ) (a : Δ p+s = 3) (b : Δ p*s = (m:ℂ)^2+9/4) :
      v t + s*f t = 0 := by
    have he : Tendsto (fun r : ℝ => exp (Δ p * r)) atBot (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
        (show 0 < (Δ p).re by norm_num [Δ,ix]))
    have hb : IsBoundedUnder (· ≤ ·) atBot ((fun z => ‖z‖) ∘ fun r => v r + s*f r) := by
      refine ⟨C + ‖s‖*C,?_⟩
      change ∀ᶠ r in atBot, ‖v r + s*f r‖ ≤ C + ‖s‖*C
      filter_upwards [eventually_le_atBot 0] with r hr
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (bc r hr).2 (mul_le_mul_of_nonneg_left (bc r hr).1 (norm_nonneg _))
    have hu := he.zero_mul_isBoundedUnder_le hb
    simp only [conserved h j (Δ p) s a b] at hu
    apply mul_left_cancel₀ (exp_ne_zero (Δ p * t))
    rw [conserved h j (Δ p) s a b, mul_zero]
    exact tendsto_nhds_unique tendsto_const_nhds hu
  obtain ⟨u,w⟩ := roots m
  have ea := e _ _ u w
  have eb := e (-m) (Δ m) ((add_comm _ _).trans u) ((mul_comm _ _).trans w)
  apply mul_left_cancel₀ (gap hm)
  linear_combination ea - eb

end Background
open Background

/-- The forced solution attracts all finite initial data. It is the only
solution with both field and velocity bounded throughout the past. -/
theorem attractor (α l m : ℝ) (f v : Wave) (hm : 0 < m)
    (h : ∀ t : ℝ, HasDerivAt f (v t) t)
    (j : ∀ t : ℝ, HasDerivAt v ((α:ℂ)*exp (ix l*t) - 3*v t - ((m:ℂ)^2+9/4)*f t) t) :
    (∃ A B : ℂ, ∀ t : ℝ, f t - driven α l m t =
      A*exp ((-Δ m)*t) + B*exp ((-Δ (-m))*t)) ∧
    Tendsto (fun t => f t - driven α l m t) atTop (𝓝 0) ∧
    ((∃ C : ℝ, ∀ t : ℝ, t ≤ 0 → ‖f t‖ ≤ C ∧ ‖v t‖ ≤ C) → f = driven α l m) := by
  let g := fun t => f t - driven α l m t
  let w := fun t => v t - ix l * driven α l m t
  have h₁ (t : ℝ) : HasDerivAt g (w t) t := (h t).sub (particular α l m t).1
  have h₂ (t : ℝ) : HasDerivAt w (-3*w t - ((m:ℂ)^2+9/4)*g t) t := by
    apply ((j t).sub (particular α l m t).2).congr_deriv
    unfold w g
    ring
  obtain ⟨A,B,e⟩ := homogeneous hm h₁ h₂
  refine ⟨⟨A,B,e⟩,?_,?_⟩
  · have ht := (mode_decay A m).add (mode_decay B (-m))
    rw [add_zero] at ht
    exact ht.congr' (.of_forall fun t => (e t).symm)
  · rintro ⟨C,b⟩
    have hb : ∃ D : ℝ, ∀ t : ℝ, t ≤ 0 → ‖g t‖ ≤ D ∧ ‖w t‖ ≤ D := by
      refine ⟨C + ‖χ α l m‖ + ‖ix l‖*‖χ α l m‖,?_⟩
      intro t ht
      have k : ‖driven α l m t‖ = ‖χ α l m‖ := by simp [driven,norm_exp,ix]
      constructor
      · unfold g
        apply (norm_sub_le _ _).trans
        rw [k]
        exact (add_le_add_left (b t ht).1 _).trans (le_add_of_nonneg_right (by positivity))
      · unfold w
        apply (norm_sub_le _ _).trans
        rw [norm_mul,k]
        exact add_le_add_left ((b t ht).2.trans (le_add_of_nonneg_right (norm_nonneg _))) _
    exact funext fun t => sub_eq_zero.mp (vanish hm h₁ h₂ hb t)

/-- The bounded past condition is realized by the forced solution itself. -/
theorem driven_bounded (α l m : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, t ≤ 0 → ‖driven α l m t‖ ≤ C ∧ ‖ix l * driven α l m t‖ ≤ C := by
  refine ⟨‖χ α l m‖ + ‖ix l‖ * ‖χ α l m‖,fun t _ => ?_⟩
  have k : ‖driven α l m t‖ = ‖χ α l m‖ := by simp [driven,norm_exp,ix]
  rw [norm_mul,k]
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (norm_nonneg _)⟩

/-- Arbitrary field and velocity data at t = 0 are admissible. -/
theorem initial_solution (α l m : ℝ) (x y : ℂ) (hm : 0 < m) :
    ∃ f v : Wave, f 0 = x ∧ v 0 = y ∧ (∀ t : ℝ, HasDerivAt f (v t) t) ∧
      (∀ t : ℝ, HasDerivAt v ((α:ℂ)*exp (ix l*t) - 3*v t - ((m:ℂ)^2+9/4)*f t) t) := by
  obtain ⟨A,B,hx,hy⟩ := Background.split (x - driven α l m 0) (y - ix l * driven α l m 0) hm
  let f := fun t => driven α l m t + (mode A (Δ m) t + mode B (Δ (-m)) t)
  let v := fun t => ix l * driven α l m t +
    (-Δ m * mode A (Δ m) t + -Δ (-m) * mode B (Δ (-m)) t)
  refine ⟨f,v,?_,?_,?_,?_⟩
  · simp only [f,mode,ofReal_zero,mul_zero,exp_zero,mul_one,hx]
    ring
  · simp only [v,mode,ofReal_zero,mul_zero,exp_zero,mul_one,hy]
    ring
  · exact fun t => (particular α l m t).1.add
      ((mode_deriv A (Δ m) t).add (mode_deriv B (Δ (-m)) t))
  · intro t
    apply ((particular α l m t).2.add (((mode_deriv A (Δ m) t).const_mul (-Δ m)).add
      ((mode_deriv B (Δ (-m)) t).const_mul (-Δ (-m))))).congr_deriv
    obtain ⟨u,w⟩ := roots m
    unfold f v
    linear_combination (Δ m*mode A (Δ m) t + Δ (-m)*mode B (Δ (-m)) t) * u -
      (mode A (Δ m) t + mode B (Δ (-m)) t) * w

end Clock
