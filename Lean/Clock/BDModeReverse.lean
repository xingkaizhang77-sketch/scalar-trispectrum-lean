module
public import Clock.InitialMode
/-! The frequency opposite to the incoming wave is two inverse powers
smaller. Integrating the mode equation once gives one power. Removing
the explicit oscillatory primitive gives the second power. -/
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

private lemma tail_primitive {f g : Wave} (d : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (h : Tendsto f atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
    (b : g =O[atTop] fun t : ℝ => (t^(n+1))⁻¹) :
    f =O[atTop] fun t : ℝ => (t^n)⁻¹ := by
  obtain ⟨C,_,hb⟩ := b.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.1 hb.bound
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : -(↑(n+1:ℕ):ℝ) < -1 := by push_cast;linarith
  apply IsBigO.of_bound (C/n)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop a] with t ht he
  have j := (integrableOn_Ioi_rpow_of_lt q ht).const_mul C
  have k : ∀ᵐ x ∂volume.restrict (Ioi t), ‖deriv f x‖ ≤ C*x^(-(↑(n+1:ℕ):ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp := ht.trans hx
    rw [(d x hp).deriv,Real.rpow_neg hp.le,Real.rpow_natCast]
    simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (x^(n+1))⁻¹)] using
      ha x (he.trans (mem_Ioi.mp hx).le)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto
    (d t ht).continuousAt.continuousWithinAt
    (fun x hx => (d x (ht.trans hx)).differentiableAt.hasDerivAt)
    (j.mono' (measurable_deriv f).aestronglyMeasurable k) h
  have bnd := norm_integral_le_of_norm_le j k
  rw [e,zero_sub,norm_neg,integral_const_mul,integral_Ioi_rpow_of_lt q ht,
    show -(↑(n+1:ℕ):ℝ)+1 = -n by push_cast;ring,
    Real.rpow_neg ht.le,Real.rpow_natCast] at bnd
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (t^n)⁻¹)]
  exact bnd.trans (le_of_eq (by ring))

private lemma inv_est (n : ℕ) :
    (fun T : ℝ => ((T:ℂ)^n)⁻¹) =O[atTop] (fun T : ℝ => (T^n)⁻¹) := by
  apply IsBigO.of_bound 1
  exact .of_forall fun x => by simp

private lemma mult_est {f : Wave} (b : f =O[atTop] fun _ => (1:ℝ)) (n : ℕ) (c : ℂ) :
    (fun T : ℝ => c*f T/T^n) =O[atTop] fun T : ℝ => (T^n)⁻¹ := by
  simpa only [one_mul,div_eq_mul_inv] using (b.const_mul_left c).mul (inv_est n)


private lemma improved {R F : Wave} (h : Tendsto R atTop (𝓝 0))
    (b : F =O[atTop] fun _ => (1:ℝ)) {p c : ℂ} (hp : p ≠ 0)
    (d : ∀ x : ℝ, 0 < x → HasDerivAt R (c*F x/(x:ℂ)^2) x)
    (e : ∀ x : ℝ, 0 < x → HasDerivAt F (p*(F x-R x)) x) :
    R =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
  have u : R =O[atTop] fun t : ℝ => (t^1)⁻¹ :=
    tail_primitive d h one_pos (mult_est b 2 c)
  let A := c/p
  let P (x : ℝ) := A*F x/(x:ℂ)^2
  have w : P =O[atTop] fun x : ℝ => (x^2)⁻¹ := mult_est b 2 A
  have z : Tendsto P atTop (𝓝 0) :=
    w.trans_tendsto (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).inv_tendsto_atTop
  let g (x : ℝ) := c*R x/(x:ℂ)^2+(2*A)*F x/(x:ℂ)^3
  have k : g =O[atTop] fun x : ℝ => (x^3)⁻¹ := by
    have v := (u.const_mul_left c).mul (inv_est 2)
    have q : (fun x : ℝ => c*R x/(x:ℂ)^2) =O[atTop] fun x : ℝ => (x^3)⁻¹ := by
      apply v.congr'
      · exact .of_forall fun _ => (div_eq_mul_inv _ _).symm
      exact .of_forall fun _ => by ring
    exact q.add (mult_est b 3 (2*A))
  have r (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => R t-P t) (g x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne'
    apply ((d x hx).sub (((e x hx).const_mul A).div ((dreal x).pow 2)
      (pow_ne_zero _ hn))).congr_deriv
    simp only [Pi.pow_apply,g,A]
    field_simp
    ring
  have v := tail_primitive r (by simpa using h.sub z) (by decide : 0 < (2:ℕ)) k
  simpa only [sub_add_cancel] using v.add w


variable {r s m : ℝ} {u du : Wave}

theorem reverse_zero (bd : BDData r s u du) (hr : 0 < r) (hs : s^2=1) :
    Tendsto (demod r s u du) atTop (𝓝 0) := by
  have b := bd.incoming.2.comp tendsto_neg_atTop_atBot
  have inv : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have a := inv.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp (H_bound bd))
  have z := (b.add a).const_mul ((s:ℂ)/(2*I*r))
  simp only [add_zero,mul_zero] at z
  have q : Tendsto (D r s u du) atTop (𝓝 0) := by
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    have rn := ofReal_ne_zero.mpr hr.ne'
    have xn := ofReal_ne_zero.mpr hx.ne'
    have se : (s:ℂ)^2=1 := by exact_mod_cast hs
    simp only [Function.comp_apply,D,J,H,freq,ofReal_neg]
    field_simp
    ring_nf
    simp only [se]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [demod,norm_mul,show ∀ t : ℝ, ‖exp (I*r*s*t)‖ = 1 from
    fun _ => by simp [norm_exp],one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp q

/-- The opposite-frequency contribution carries two inverse powers of T
even though each of the field and velocity alone has a first-order tail. -/
theorem reverse_decay (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) :
    demod r s u du =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
  have b : (fun T : ℝ => exp (I*r*s*T)*H u T) =O[atTop] fun _ => (1:ℝ) := by
    obtain ⟨C,hC⟩ := (H_bound bd).bound
    apply IsBigO.of_bound C
    filter_upwards [hC] with t ht
    simpa [norm_exp] using ht
  have rn := ofReal_ne_zero.mpr hr.ne'
  have sn := ofReal_ne_zero.mpr (by intro e;rw [e] at hs;norm_num at hs : s ≠ 0)
  have se : (s:ℂ)^2=1 := by exact_mod_cast hs
  apply improved (reverse_zero bd hr hs) b (p := 2*I*r*s) (c := (s:ℂ)*extra m/(2*I*r))
    (by simp [rn,sn])
  · intro t ht
    apply (demod_deriv hu hr hs ht).congr_deriv
    ring
  intro x hx
  apply ((((dreal x).const_mul (I*r*s)).cexp).mul (H_deriv hu hx)).congr_deriv
  unfold demod D
  field_simp
  ring_nf
  simp only [se]
  ring

end Clock.Bulk.SK.Initial
