module
public import Clock.HardTailMaximum
/-! A large-frequency estimate using a two-term approximate solution of the
energy equation. The error bound is uniform up to the folded endpoint. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn
def P (r x : ℝ) := x*(x^2-r^2)
def C (r x : ℝ) := 2*x^2+r^2+3*x*(x-r)/2
def D (m w r x : ℝ) := 2*m*x^2+w*x*(x-r)
def A (r x : ℝ) := x*r/(x+r)^2
def V (m w r n x : ℝ) : ℂ := C r x-I*n*D m w r x
def op (r : ℝ) (f : Wave) (x : ℝ) : ℂ := P r x*deriv f x + C r x*f x
def principal (m w r x : ℝ) : ℂ := (A r x:ℂ)/D m w r x
def nextTerm (m w r x : ℝ) : ℂ :=
  (op r (principal m w r) x+1/w)/(I*D m w r x)
def Equation (m w r a n : ℝ) (g : Wave) : Prop :=
  ∀ x ∈ Icc r a, DifferentiableAt ℝ g x ∧
    P r x*deriv g x + V m w r n x*g x = -I*(n*A r x+n/s (n*w))

@[fun_prop] private lemma ofReal_smooth {n : WithTop ℕ∞} (x : ℝ) :
    ContDiffAt ℝ n (fun y : ℝ => (y:ℂ)) x := ofRealCLM.contDiff.contDiffAt

variable {m w r a x : ℝ} (hm : 0 < m) (hw : 0 < w) (hr : 0 < r)

include hm hw hr in
lemma D_pos (hx : r ≤ x) : 0 < D m w r x := by
  have h := hr.trans_le hx
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hx))

include hm hw hr in
lemma smooth (hx : r ≤ x) :
    ContDiffAt ℝ 2 (principal m w r) x ∧ ContDiffAt ℝ 1 (nextTerm m w r) x := by
  have h := hr.trans_le hx
  have e : (D m w r x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (D_pos hm hw hr hx).ne'
  have u : ContDiffAt ℝ 2 (principal m w r) x := by
    unfold principal A D
    unfold D at e
    simp only [div_eq_mul_inv]
    fun_prop (disch := first | exact e | positivity)
  refine ⟨u,?_⟩
  have du := u.derivWithin (m := 1) (by norm_num)
  have v := u.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  unfold nextTerm op P C D
  unfold D at e
  simp only [div_eq_mul_inv]
  fun_prop (disch := first | exact mul_ne_zero I_ne_zero e | positivity)

include hm hw hr in
lemma residual_continuous (hx : r ≤ x) :
    ContinuousAt (op r (nextTerm m w r)) x := by
  have v := (smooth hm hw hr hx).2
  have f := v.continuousAt
  have d := (v.derivWithin (m := 0) (by norm_num)).continuousAt
  unfold op P C
  fun_prop

private def remainder (m w r n : ℝ) (g : Wave) : Wave :=
  fun x => g x - (principal m w r x + nextTerm m w r x/n)

include hm hw hr in
private lemma residual {g : Wave} {n : ℝ} (hn : 0 < n)
    (h : Equation m w r a n g) (hx : x ∈ Icc r a) :
    let f := remainder m w r n g
    DifferentiableAt ℝ f x ∧
    P r x*deriv f x + V m w r n x*f x =
      1/(w:ℂ)-I*n/s (n*w) - op r (nextTerm m w r) x/n := by
  intro f
  obtain ⟨u,v⟩ := smooth hm hw hr hx.1
  have d := (h x hx).1.hasDerivAt.sub (((u.differentiableAt (by norm_num)).hasDerivAt).add
    ((v.differentiableAt (by norm_num)).hasDerivAt.div_const n))
  refine ⟨d.differentiableAt,?_⟩
  have z := (h x hx).2
  have e := ofReal_ne_zero.mpr (D_pos hm hw hr hx.1).ne'
  have k : I*D m w r x*nextTerm m w r x = op r (principal m w r) x + 1/w := by
    rw [nextTerm,mul_div_cancel₀ _ (mul_ne_zero I_ne_zero e)]
  have j : (D m w r x:ℂ)*principal m w r x = A r x := by rw [principal,mul_div_cancel₀ _ e]
  change P r x*deriv (fun y => g y - (principal m w r y + nextTerm m w r y/n)) x +
    V m w r n x*(g x - (principal m w r x + nextTerm m w r x/n)) = _
  erw [d.deriv]
  unfold op at k ⊢
  unfold V at z ⊢
  have hne := ofReal_ne_zero.mpr hn.ne'
  linear_combination (norm := (field_simp; ring1)) z + k + I*n*j

include hw in
lemma source_small :
    Tendsto (fun n : ℝ => 1/(w:ℂ)-I*n/s (n*w)) atTop (𝓝 0) := by
  have d := ofReal_ne_zero.mpr hw.ne'
  have z : ix w ≠ 0 := by simp [ix,d]
  have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (3/2:ℂ))).const_sub (ix w)
  rw [ofReal_zero,mul_zero,sub_zero] at h
  have k := ((tendsto_const_nhds (x := I)).div h z).const_sub (1/(w:ℂ))
  rw [show 1/(w:ℂ)-I/ix w = 0 by unfold ix;field_simp;ring] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne := ofReal_ne_zero.mpr hn.ne'
  rw [Pi.div_apply,ofReal_inv,show ix w-3/2*(n:ℂ)⁻¹ = s (n*w)/n by unfold s ix;push_cast;field_simp]
  rw [div_div_eq_mul_div]

include hm hw hr in
/-- No large-parameter estimates on the mixed field are required. -/
theorem leading (ha : r ≤ a) (g : ℝ → Wave)
    (h : ∀ᶠ n in atTop, Equation m w r a n (g n)) :
    Tendsto (fun n => g n a) atTop (𝓝 (principal m w r a)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (op r (nextTerm m w r)) (Icc r a) from fun _ hx =>
      (residual_continuous hm hw hr hx.1).continuousWithinAt)
  have hh := ((source_small hw).norm.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K)).div_const
    (r^2)
  rw [norm_zero,mul_zero,add_zero,zero_div] at hh
  have t : Tendsto (fun n => remainder m w r n (g n) a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [h,eventually_gt_atTop 0] with n hg hn
    apply (le_div_iff₀' (by positivity : 0 < r^2)).mpr
    apply control (P := P r) (V := V m w r n) ha (by positivity)
      (by simp [P]) (fun x hx => (residual hm hw hr hn hg hx).1)
    intro x hx
    have hx' := hr.trans_le hx.1
    have ex := sub_nonneg.mpr hx.1
    refine ⟨mul_nonneg hx'.le (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hx.1 _)),?_,?_⟩
    · simp only [V,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,C]
      nlinarith [mul_nonneg hx'.le ex]
    rw [(residual hm hw hr hn hg hx).2]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div,norm_real,Real.norm_of_nonneg hn.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hK x hx) (by positivity)
  have v := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (nextTerm m w r a)).const_add
    (principal m w r a)
  have u := t.add v
  simpa only [remainder,ofReal_zero,mul_zero,add_zero,zero_add,ofReal_inv,
    ← div_eq_mul_inv,sub_add_cancel] using u
end Clock.Bulk.Energy
