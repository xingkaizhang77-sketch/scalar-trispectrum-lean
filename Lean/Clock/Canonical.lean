module
public import Clock.Velocity

/-! Vacuum normalization from a single canonical commutator.
No incoming amplitude or velocity is prescribed. For a real mass
parameter the free equation transports the symplectic form, including
the pairing with a conjugate solution. -/
open Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

/-- Only the positive-frequency field condition, with unknown coefficient. -/
def PositiveFrequency (k : ℝ) (u : Wave) : Prop :=
  ∃ C : ℂ, Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 C)

/-- At η = −1 the conformal canonical momentum is the field derivative. -/
def CanonicalAt (u du : Wave) : Prop :=
  u (-1)*conj (du (-1)) - du (-1)*conj (u (-1)) = I

variable {k : ℝ} {z C : ℂ} {u du v dv : Wave}

/-- For arbitrary indicial root z the residual field u/η − C exp(−ikη)
obeys a forced oscillator equation whose source decays at early times. -/
theorem positive_velocity (h : Free k z u du)
    (a : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 C)) :
    Tendsto (fun x : ℝ => du x/x * exp (ix k*x)) atBot (𝓝 (-ix k*C)) := by
  let f := fun x : ℝ => u x/x - C*exp (-ix k*x)
  let df := fun x : ℝ => du x/x - u x/(x:ℂ)^2 + ix k*C*exp (-ix k*x)
  let ddf := fun x : ℝ => -(k:ℂ)^2*f x + (2-z*(3-z))*(u x/x)*((x:ℂ)⁻¹)^2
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
  have unit (x : ℝ) : ‖exp (ix k*x)‖ = 1 := by simp [norm_exp,ix]
  have cancel (x : ℝ) : exp (-ix k*x)*exp (ix k*x) = 1 := by
    rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
  have rot (F : Wave) : Tendsto (fun x : ℝ => F x*exp (ix k*x)) atBot (𝓝 0) ↔
      Tendsto F atBot (𝓝 0) := by
    conv_lhs => rw [tendsto_zero_iff_norm_tendsto_zero]
    conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul,unit,mul_one]
  have hf : Tendsto f atBot (𝓝 0) := by
    have w := a.sub_const C
    rw [sub_self] at w
    apply (rot _).mp
    simpa only [f,sub_mul,mul_assoc,cancel,mul_one] using w
  have hdd : Tendsto ddf atBot (𝓝 0) := by
    have w := (a.mul (inv.pow 2)).const_mul (2-z*(3-z))
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at w
    apply (rot _).mp
    have r := (((rot _).mpr hf).const_mul (-(k:ℂ)^2)).add w
    rw [mul_zero,add_zero] at r
    apply r.congr
    intro x
    unfold ddf
    ring
  have p := (rot _).mpr (past_derivative d dd hf hdd)
  have t := (p.add (a.mul inv)).sub_const (ix k*C)
  simp only [mul_zero,add_zero,zero_sub,← neg_mul] at t
  apply t.congr'
  filter_upwards with x
  simp only [df,add_mul,sub_mul,mul_assoc,cancel,mul_one]
  ring

private def wr (u du v dv : Wave) (x : ℝ) :=
  (u x * dv x - du x * v x)/(x:ℂ)^2

private lemma conserved (hu : Free k z u du) (hv : Free k z v dv)
    {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    wr u du v dv x = wr u du v dv y := by
  have d (t : ℝ) (ht : t < 0) : HasDerivAt (wr u du v dv) 0 t := by
    have n := ofReal_ne_zero.mpr ht.ne
    apply ((((hu.d t ht).mul (hv.dd t ht)).sub ((hu.dd t ht).mul (hv.d t ht))).div
      ((dreal t).pow 2) (pow_ne_zero _ n)).congr_deriv
    simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    field_simp
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := wr u du v dv) (f' := fun _ => 0) (a := y) (b := x)
    (fun _ h => d _ (negInterval hy hx h)) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using e.symm)

private lemma conjugate_free (hz : conj (z*(3-z)) = z*(3-z)) (hu : Free k z u du) :
    Free k z (fun x => conj (u x)) (fun x => conj (du x)) := by
  refine ⟨fun x hx => (hu.d x hx).star,?_⟩
  intro x hx
  apply (hu.dd x hx).star.congr_deriv
  have h : conj (potential k z x) = potential k z x := by
    rw [potential,map_add,hz]
    simp
  simp only [star_def,map_div₀,map_sub,map_pow,conj_ofReal,h,map_mul,map_ofNat]

theorem canonical_transport (hz : conj (z*(3-z)) = z*(3-z)) (hu : Free k z u du)
    (cu : CanonicalAt u du) {x : ℝ} (hx : x < 0) :
    u x * conj (du x) - du x * conj (u x) = I*(x:ℂ)^2 := by
  have h := conserved hu (conjugate_free hz hu) hx (show (-1:ℝ) < 0 by norm_num)
  unfold CanonicalAt at cu
  simp only [wr,cu,ofReal_neg,ofReal_one,neg_sq,one_pow,div_one] at h
  exact (div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))).mp h

private lemma positive_cross (hu : Free k z u du) (hv : Free k z v dv)
    (pu : PositiveFrequency k u) (pv : PositiveFrequency k v)
    {x : ℝ} (hx : x < 0) : u x * dv x - du x * v x = 0 := by
  obtain ⟨A,hu'⟩ := pu
  obtain ⟨B,hv'⟩ := pv
  have e := ((hu'.mul (positive_velocity hv hv')).sub ((positive_velocity hu hu').mul hv')).norm
  rw [show A*(-ix k*B) - -ix k*A*B = 0 by ring,norm_zero] at e
  have t : Tendsto (fun _ : ℝ => ‖wr u du v dv x‖) atBot (𝓝 0) := by
    apply e.congr'
    filter_upwards [eventually_lt_atBot 0] with y hy
    rw [← conserved hu hv hy hx,← show wr u du v dv y * exp (ix k*y) * exp (ix k*y) =
      (u y/y*exp (ix k*y))*(dv y/y*exp (ix k*y)) -
      (du y/y*exp (ix k*y))*(v y/y*exp (ix k*y)) by unfold wr; ring]
    simp [ix,norm_exp]
  have e0 : wr u du v dv x = 0 := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)
  simpa using (div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))).mp e0

/-- Two positive-frequency modes with the canonical commutator at one time
coincide up to a constant phase, for both the field and its derivative. -/
theorem canonical_unique (hz : conj (z*(3-z)) = z*(3-z))
    (hu : Free k z u du) (hv : Free k z v dv)
    (pu : PositiveFrequency k u) (pv : PositiveFrequency k v)
    (cu : CanonicalAt u du) (cv : CanonicalAt v dv) :
    ∃ ζ : ℂ, ζ * conj ζ = 1 ∧ ∀ x : ℝ, x < 0 → u x = ζ * v x ∧ du x = ζ * dv x := by
  let ζ := wr u du (fun y => conj (v y)) (fun y => conj (dv y)) (-1) / I
  have point (x : ℝ) (hx : x < 0) : u x = ζ * v x ∧ du x = ζ * dv x := by
    have a := positive_cross hu hv pu pv hx
    have c := canonical_transport hz hv cv hx
    have b : u x*conj (dv x) - du x*conj (v x) =
        ζ * (v x*conj (dv x) - dv x*conj (v x)) := by
      rw [c,show ζ = wr u du (fun y => conj (v y)) (fun y => conj (dv y)) x / I by
        unfold ζ;rw [conserved hu (conjugate_free hz hv) hx (by norm_num : (-1:ℝ)<0)]]
      unfold wr
      field_simp [I_ne_zero,ofReal_ne_zero.mpr hx.ne]
    have ne : v x * conj (dv x) - dv x * conj (v x) ≠ 0 := by
      rw [c]
      exact mul_ne_zero I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))
    constructor <;> apply mul_right_cancel₀ ne
    · linear_combination v x*b - conj (v x)*a
    · linear_combination dv x*b - conj (dv x)*a
  refine ⟨ζ,?_,point⟩
  obtain ⟨p,q⟩ := point (-1) (by norm_num)
  unfold CanonicalAt at cu cv
  rw [p,q,map_mul,map_mul] at cu
  apply mul_right_cancel₀ I_ne_zero
  linear_combination cu - (ζ * conj ζ)*cv

/-- Every unequal-time two-point contraction, including either or both
time derivatives, is independent of the remaining phase. -/
theorem canonical_two_point (hz : conj (z*(3-z)) = z*(3-z))
    (hu : Free k z u du) (hv : Free k z v dv)
    (pu : PositiveFrequency k u) (pv : PositiveFrequency k v)
    (cu : CanonicalAt u du) (cv : CanonicalAt v dv)
    {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    u x * conj (u y) = v x * conj (v y) ∧
    du x * conj (u y) = dv x * conj (v y) ∧
    u x * conj (du y) = v x * conj (dv y) ∧
    du x * conj (du y) = dv x * conj (dv y) := by
  obtain ⟨ζ,hζ,e⟩ := canonical_unique hz hu hv pu pv cu cv
  have eq (a b : ℂ) : ζ*a * conj (ζ*b) = a * conj b := by
    rw [map_mul,mul_mul_mul_comm,hζ,one_mul]
  simp only [(e x hx).1,(e x hx).2,(e y hy).1,(e y hy).2,eq,and_self]

/-- The frequency must be positive and the incoming field has nonzero
norm fixed by the canonical commutator. No division is needed until the
normalization identity has excluded the zero-frequency solution. -/
theorem canonical_amplitude (hz : conj (z*(3-z)) = z*(3-z)) (hu : Free k z u du)
    (a : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 C))
    (cu : CanonicalAt u du) :
    0 < k ∧ C ≠ 0 ∧ C * conj C = 1/(2*(k:ℂ)) := by
  have b := positive_velocity hu a
  have dual {f : Wave} {A : ℂ} (h : Tendsto f atBot (𝓝 A)) :
      Tendsto (fun x => conj (f x)) atBot (𝓝 (conj A)) :=
    continuous_star.continuousAt.tendsto.comp h
  have lim := (a.mul (dual b)).sub (b.mul (dual a))
  have e : Tendsto (fun _ : ℝ => (I:ℂ)) atBot
      (𝓝 (C*conj (-ix k*C) - (-ix k*C)*conj C)) := by
    apply lim.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have p : exp (ix k*x)*conj (exp (ix k*x)) = 1 := by
      rw [← exp_conj,← exp_add]
      simp [ix]
    have h := canonical_transport hz hu cu hx
    simp only [map_mul,map_div₀,conj_ofReal]
    rw [show u x/↑x * exp (ix k*x) * (conj (du x)/↑x * conj (exp (ix k*x))) -
        du x/↑x * exp (ix k*x) * (conj (u x)/↑x * conj (exp (ix k*x))) =
        (u x * conj (du x) - du x * conj (u x)) / (x:ℂ)^2 *
          (exp (ix k*x) * conj (exp (ix k*x))) by ring,h,p,mul_one,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))]
  have w := tendsto_nhds_unique e tendsto_const_nhds
  have g : 2*(k:ℂ)*(C*conj C) = 1 := by
    apply mul_right_cancel₀ I_ne_zero
    simp only [map_mul,map_neg,ix,conj_I,conj_ofReal] at w
    linear_combination w
  have gr : 2*k*normSq C = 1 := by
    apply ofReal_injective
    rw [ofReal_mul,ofReal_mul,ofReal_ofNat,ofReal_one,← mul_conj]
    exact g
  have hk : 0 < k := by
    by_contra! he
    have z := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two he)
      (normSq_nonneg C)
    linarith
  have hC : C ≠ 0 := by intro h; simp [h] at g
  refine ⟨hk,hC,?_⟩
  exact (eq_div_iff (by simp [hk.ne'])).mpr (by rwa [mul_comm])

end Clock.Bulk
