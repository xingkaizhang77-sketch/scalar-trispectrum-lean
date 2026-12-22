module
public import Clock.HardStabilityLimit
/-! Compare the endpoint determined by the forcing to a two-term trial
solution. The comparison is performed before differentiating any limit. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn

variable {m w r a n x : ℝ} (hm : 0 < m) (hw : 0 < w) (hr : 0 < r)

private def trial (m w r n : ℝ) : Wave :=
  fun x => principal m w r x + nextTerm m w r x/n

include hm hw hr in
private lemma trial_eq (hn : 0 < n) (hx : r ≤ x) :
    let f := trial m w r n
    DifferentiableAt ℝ f x ∧
    -I*(n*A r x+n/s (n*w)) - (P r x*deriv f x + V m w r n x*f x) =
      1/(w:ℂ)-I*n/s (n*w) - op r (nextTerm m w r) x/n := by
  intro f
  obtain ⟨u,v⟩ := smooth hm hw hr hx
  have d := ((u.differentiableAt (by norm_num)).hasDerivAt).add
    ((v.differentiableAt (by norm_num)).hasDerivAt.div_const n)
  refine ⟨d.differentiableAt,?_⟩
  have e := ofReal_ne_zero.mpr (D_pos hm hw hr hx).ne'
  have k : I*D m w r x*nextTerm m w r x = op r (principal m w r) x + 1/w := by
    rw [nextTerm,mul_div_cancel₀ _ (mul_ne_zero I_ne_zero e)]
  have j : (D m w r x:ℂ)*principal m w r x = A r x := by rw [principal,mul_div_cancel₀ _ e]
  unfold f trial
  erw [d.deriv]
  unfold op at k ⊢
  unfold V
  have hne := ofReal_ne_zero.mpr hn.ne'
  linear_combination (norm := (field_simp; ring1)) k + I*n*j

private def pack (w r n : ℝ) (B : ℂ) (f : Wave) : Wave :=
  fun y => B/n*((y:ℂ)+r)^(-s (n*w))*f y

include hr in
private lemma pack_eq (m w n : ℝ) (B : ℂ) {f : Wave} (h : DifferentiableAt ℝ f x)
    (hx : r ≤ x) :
    DifferentiableAt ℝ (pack w r n B f) x ∧
    operator m r n (pack w r n B f) x =
      B/n*((x:ℂ)+r)^(-s (n*w))*(P r x*deriv f x + V m w r n x*f x) := by
  have h₁ : 0 < x+r := add_pos (hr.trans_le hx) hr
  have hn : (x:ℂ)+r ≠ 0 := by exact_mod_cast h₁.ne'
  have hd := (((hasDerivAt_id' (x:ℂ)).add_const (r:ℂ)).cpow_const (c := -s (n*w))
    (mem_slitPlane_iff.mpr (.inl (by simpa using h₁)))).comp_ofReal
  rw [cpow_sub _ _ hn,cpow_one,mul_one] at hd
  have e := (hd.const_mul (B/n)).mul h.hasDerivAt
  refine ⟨e.differentiableAt,?_⟩
  have v : V m w r n x + (P r x:ℂ)*s (n*w)/((x:ℂ)+r) =
      2*(x:ℂ)^2*Δ (-(n*m))-((x:ℂ)^2-r^2) := by
    unfold P V C D Δ s ix
    push_cast
    field_simp
    ring
  rw [operator,← v]
  unfold pack
  erw [e.deriv]
  ring

include hm hw hr in
private lemma trial_bound (hn : 0 < n) (B : ℂ) (hs : a+r=1) (hx : x ∈ Icc r a)
    {K : ℝ} (hK : ‖op r (nextTerm m w r) x‖ ≤ K) :
    let f := pack w r n B (trial m w r n)
    DifferentiableAt ℝ f x ∧
    ‖source w r n B x - operator m r n f x‖ ≤
      ‖B/n‖*(‖1/(w:ℂ)-I*n/s (n*w)‖+K*n⁻¹) := by
  intro f
  obtain ⟨df,t⟩ := trial_eq hm hw hr hn hx.1
  obtain ⟨dg,p⟩ := pack_eq hr m w n B df hx.1
  refine ⟨dg,?_⟩
  have h₁ := add_pos (hr.trans_le hx.1) hr
  have z : ‖((x:ℂ)+r)^(-s (n*w))‖ ≤ 1 := by
    rw [← ofReal_add,norm_cpow_eq_rpow_re_of_pos h₁]
    apply Real.rpow_le_one h₁.le (by linarith [hx.2])
    norm_num [s,ix]
  have k : source w r n B x = B/n*((x:ℂ)+r)^(-s (n*w))*(-I*(n*A r x+n/s (n*w))) := by
    have hn' := ofReal_ne_zero.mpr hn.ne'
    unfold source
    field_simp
    ring
  unfold f
  rw [k,p,← mul_sub,t,norm_mul,norm_mul]
  apply mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) z) _ (norm_nonneg _) (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div,norm_real,Real.norm_of_nonneg hn.le,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

include hm hw hr in
theorem closure_asymptotic (ha : r ≤ a) (hs : a+r=1) (B X : Wave)
    (hb : ∀ᶠ n in atTop, B n ≠ 0)
    (h : ∀ᶠ n in atTop, Closure m r a n (source w r n (B n)) (X n)) :
    Tendsto (fun n => n*X n/B n) atTop (𝓝 (principal m w r a)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (op r (nextTerm m w r)) (Icc r a) from fun _ hx =>
      (residual_continuous hm hw hr hx.1).continuousWithinAt)
  have hh := ((source_small hw).norm.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K)).div_const
    (r^2)
  rw [norm_zero,mul_zero,add_zero,zero_div] at hh
  have t : Tendsto (fun n => n*X n/B n - trial m w r n a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [h,hb,eventually_gt_atTop 0] with n hg nb hn
    apply (le_div_iff₀' (by positivity : 0 < r^2)).mpr
    let f := pack w r n (B n) (trial m w r n)
    have c := Closure.bound hr ha hg (Closure.exact (f := f)
      (fun x hx => (trial_bound hm hw hr hn (B n) hs hx (hK x hx)).1))
      (fun x hx => (trial_bound hm hw hr hn (B n) hs hx (hK x hx)).2)
    have hn' := ofReal_ne_zero.mpr hn.ne'
    have ne : ‖B n/n‖ > 0 := norm_pos_iff.mpr (div_ne_zero nb hn')
    have u : X n - f a = B n/n*(n*X n/B n - trial m w r n a) := by
      have k : (a:ℂ)+r=1 := by exact_mod_cast hs
      unfold f pack
      rw [k,one_cpow]
      field_simp
    rw [u,norm_mul,mul_left_comm] at c
    exact le_of_mul_le_mul_left c ne
  have v := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (nextTerm m w r a)).const_add
    (principal m w r a)
  simpa only [trial,ofReal_zero,mul_zero,add_zero,zero_add,ofReal_inv,
    ← div_eq_mul_inv,sub_add_cancel] using t.add v
end Clock.Bulk.Energy
