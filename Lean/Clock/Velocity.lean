module
public import Clock.Vacuum

/-! Positive frequency for the field fixes its canonical velocity by the
free equation. This eliminates independent derivative data at past infinity. -/
open Complex Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

/-- On the unit interval to the right of x, the derivative of
f(t) + (x+1−t)f'(t) only involves the second derivative. -/
theorem past_derivative {f df ddf : Wave}
    (d : ∀ x : ℝ, x < 0 → HasDerivAt f (df x) x)
    (dd : ∀ x : ℝ, x < 0 → HasDerivAt df (ddf x) x)
    (hf : Tendsto f atBot (𝓝 0)) (hdd : Tendsto ddf atBot (𝓝 0)) :
    Tendsto df atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hf _ h).and
    ((Metric.tendsto_nhds.mp hdd _ h).and (eventually_lt_atBot 0)))
  simp only [dist_zero_right] at ha ⊢
  filter_upwards [eventually_le_atBot (a-1)] with x hx
  have lt : x+1 ≤ a := by linarith
  let g := fun t : ℝ => f t + ((x:ℂ)+1-t)*df t
  let dg := fun t : ℝ => ((x:ℂ)+1-t)*ddf t
  have hdg (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      HasDerivWithinAt g (dg t) (Icc x (x+1)) t := by
    have hn := (ha t (ht.2.trans lt)).2.2
    apply HasDerivAt.hasDerivWithinAt
    apply ((d t hn).add (((dreal t).const_sub ((x:ℂ)+1)).mul (dd t hn))).congr_deriv
    unfold dg
    ring
  have b (t : ℝ) (ht : t ∈ Ico x (x+1)) : ‖dg t‖ ≤ ε/3 := by
    have u : ‖(x:ℂ)+1-t‖ ≤ 1 := by
      rw [← ofReal_one,← ofReal_add,← ofReal_sub,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
      linarith [ht.1]
    unfold dg
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (ha t (ht.2.le.trans lt)).2.1.le
  have m := norm_image_sub_le_of_norm_deriv_le_segment' hdg b (x+1)
    (right_mem_Icc.mpr (by linarith))
  simp [g] at m
  have w := norm_sub_le (f (x+1)-f x) (f (x+1)-(f x+df x))
  rw [show f (x+1)-f x-(f (x+1)-(f x+df x)) = df x by ring] at w
  linarith [norm_sub_le (f (x+1)) (f x),(ha (x+1) lt).1,(ha x (by linarith)).1]

private lemma phase_zero {f : Wave} (hf : Tendsto f atBot (𝓝 0)) (k : ℝ) :
    Tendsto (fun x : ℝ => f x * exp (ix k*x)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  simpa only [norm_mul,show ∀ x : ℝ, ‖exp (ix k*x)‖ = 1 from
    fun x => by simp [norm_exp,ix],mul_one] using hf

/-- For the rescaled field u/η, the residual from its incident plane
wave solves a forced oscillator equation with a decaying source. -/
theorem velocity_of_field {k m : ℝ} {u du : Wave}
    (h : Free k (Δ m) u du)
    (a : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 (incomingNorm k))) :
    Tendsto (fun x : ℝ => du x/x * exp (ix k*x)) atBot (𝓝 (-ix k*incomingNorm k)) := by
  let C := incomingNorm k
  let f := fun x : ℝ => u x/x - C*exp (-ix k*x)
  let df := fun x : ℝ => du x/x - u x/(x:ℂ)^2 + ix k*C*exp (-ix k*x)
  let ddf := fun x : ℝ => -(k:ℂ)^2*f x +
    (2-Δ m*(3-Δ m))*(u x/x)*((x:ℂ)⁻¹)^2
  have d (x : ℝ) (hx : x < 0) : HasDerivAt f (df x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply (((h.d x hx).div (dreal x) hn).sub
      (((dreal x).const_mul (-ix k)).cexp.const_mul C)).congr_deriv
    unfold df
    field_simp
    ring
  have dd (x : ℝ) (hx : x < 0) : HasDerivAt df (ddf x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply ((((h.dd x hx).div (dreal x) hn).sub
      ((h.d x hx).div ((dreal x).pow 2) (pow_ne_zero 2 hn))).add
      (((dreal x).const_mul (-ix k)).cexp.const_mul (ix k*C))).congr_deriv
    simp only [ddf,f,potential,Pi.pow_apply,ix]
    field_simp
    ring_nf
    simp [I_sq]
  have inv : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal
  have e (x : ℝ) : exp (ix k*x)*exp (-ix k*x) = 1 := by
    rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
  have g : ix (-k) = -ix k := by simp [ix]
  have hf : Tendsto f atBot (𝓝 0) := by
    have w := a.sub_const (incomingNorm k)
    rw [sub_self] at w
    simpa only [f,C,g,sub_mul,mul_assoc,e,mul_one] using phase_zero w (-k)
  have hdd : Tendsto ddf atBot (𝓝 0) := by
    have w := a.mul (inv.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at w
    have p := (hf.const_mul (-(k:ℂ)^2)).add
      ((phase_zero w (-k)).const_mul (2-Δ m*(3-Δ m)))
    simp only [mul_zero,add_zero,g] at p
    apply p.congr'
    refine .of_forall fun x => ?_
    unfold ddf
    linear_combination (2-Δ m*(3-Δ m))*(u x/x)*((x:ℂ)⁻¹)^2 * e x
  have p := phase_zero (past_derivative d dd hf hdd) k
  have t := (p.add (a.mul inv)).sub_const (ix k*incomingNorm k)
  simp only [mul_zero,add_zero,zero_sub,← neg_mul] at t
  apply t.congr'
  refine .of_forall fun x => ?_
  simp only [df,C,add_mul,sub_mul,mul_assoc,mul_comm (exp (-ix k*x)),e,mul_one]
  ring

end Clock.Bulk
