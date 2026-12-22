module
public import Clock.FiniteResponse

/-! Polynomial control of the second frequency. The leading response
formula of the first frequency need not apply here. A comparison with
the zero solution bounds the twice-weighted moment and the endpoint
equation then bounds the next moment. -/
open Complex Filter Set Asymptotics
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

variable {l m p q r t u a w : ℝ}

/-- Reflection of the Gamma function cancels the hyperbolic factor
even on the opposite frequency branch. -/
private lemma pref_norm (w p q r : ℝ) : ‖pref w p q r‖ = ‖pref 0 p q r‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have f (z : ℝ) : normSq (2*Complex.sinh (angle z)*Gamma (s z+2)) = 2*Real.pi := by
    rw [show s z+2 = 1/2 + ix z by unfold s; ring]
    simp only [normSq_mul,normSq_ofNat,(BD.hyper z).2,half_norm,BD.ch]
    field_simp [(Real.cosh_pos _).ne']
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,pref,pref,normSq_div,normSq_div,f,f]

private lemma source_norm (hr : 0 < r) (hs : a+r=1) (p q w n : ℝ)
    {x : ℝ} (hx : x ∈ Icc r a) :
    ‖Energy.source w r n (pref (n*w) p q r) x‖ ≤ ‖pref 0 p q r‖*2 := by
  have hx' := hr.trans_le hx.1
  have h := add_pos hx' hr
  have b : ‖((x:ℂ)+r)^(-s (n*w))‖ ≤ 1 := by
    rw [← ofReal_add,norm_cpow_eq_rpow_re_of_pos h]
    apply Real.rpow_le_one h.le (by linarith [hx.2])
    norm_num [s,ix]
  have c : ‖1/s (n*w)‖ ≤ 1 := by
    have e : (1:ℝ) ≤ ‖s (n*w)‖ := by
      apply le_trans _ (abs_re_le_norm _)
      norm_num [s,ix]
    rw [norm_div,norm_one]
    exact div_le_one_of_le₀ e (norm_nonneg _)
  have d : ‖(Energy.A r x:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_of_nonneg (by unfold Energy.A; positivity : 0 ≤ Energy.A r x)]
    unfold Energy.A
    exact div_le_one_of_le₀ (by nlinarith [mul_pos hx' hr]) (sq_nonneg _)
  rw [Energy.source,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,pref_norm]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) b)
    ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (norm_nonneg _)

private lemma closure_norm (hr : 0 < r) (ha : r ≤ a) (hs : a+r=1) {X : ℂ} {n : ℝ}
    (h : Closure m r a n (Energy.source w r n (pref (n*w) p q r)) X) :
    ‖X‖ ≤ ‖pref 0 p q r‖*2/r^2 := by
  have z : Closure m r a n (fun _ => 0) 0 := by
    have e := Closure.exact (m := m) (r := r) (a := a) (n := n) (f := fun _ => 0)
      (fun _ _ => differentiableAt_const _)
    have u : Energy.operator m r n (fun _ => 0) = fun _ => 0 := by funext x; simp [Energy.operator]
    rw [u] at e
    exact e
  apply (le_div_iff₀' (sq_pos_of_pos hr)).mpr
  simpa only [sub_zero] using Closure.bound hr ha h z
    (fun _ hx => by rw [sub_zero]; exact source_norm hr hs p q w n hx)

private lemma one_linear :
    (fun _ : ℝ => (1:ℝ)) =O[atTop] (fun n : ℝ => n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa using hn.trans (le_abs_self n)

private lemma endpoint_linear (hr : 0 < r) (ha : r < a) (hs : a+r=1)
    {X Z : Wave}
    (h : ∀ n : ℝ, 0 < n → Closure m r a n (Energy.source w r n (pref (n*w) p q r)) (X n))
    (e : ∀ n : ℝ, 0 < n → Endpoint m w r a n (pref (n*w) p q r) (X n) (Z n)) :
    X =O[atTop] (fun n : ℝ => n) ∧ Z =O[atTop] (fun n : ℝ => n) := by
  have hX : X =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
    apply IsBigO.of_bound (‖pref 0 p q r‖*2/r^2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa using closure_norm hr ha.le hs (h n hn)
  have hS : (fun n : ℝ => Energy.source w r n (pref (n*w) p q r) a) =O[atTop]
      (fun _ : ℝ => (1:ℝ)) := by
    apply IsBigO.of_bound (‖pref 0 p q r‖*2)
    exact .of_forall fun n => by simpa using source_norm hr hs p q w n (right_mem_Icc.mpr ha.le)
  have c (z : ℂ) : (fun _ : ℝ => z) =O[atTop] (fun n : ℝ => n) :=
    (isBigO_const_one ℝ z _).trans one_linear
  have N : (fun n : ℝ => (n:ℂ)) =O[atTop] (fun n : ℝ => n) :=
    IsBigO.of_bound 1 (.of_forall fun _ => by simp)
  have d : (fun n : ℝ => Δ (-(n*m))) =O[atTop] (fun n : ℝ => n) := by
    apply ((c (3/2)).add (N.const_mul_left (-ix m))).congr' _ EventuallyEq.rfl
    exact .of_forall fun _ => by unfold Δ ix;push_cast;ring
  have b := (d.const_mul_left (2*(a:ℂ)^2)).sub (c ((a:ℂ)^2-r^2))
  have v := (b.mul hX).congr' EventuallyEq.rfl
    (show (fun n : ℝ => n*1) =ᶠ[atTop] (fun n => n) by simp)
  refine ⟨hX.trans one_linear,?_⟩
  apply (((hS.trans one_linear).sub v).const_mul_left (-I*P r a)⁻¹).congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (P r a:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (hr.trans ha) (sub_pos.mpr (by nlinarith))).ne'
  have eq := e n hn
  unfold Endpoint at eq
  change (_:ℂ)⁻¹*(Energy.source _ _ _ _ _ - _ * _) = _
  rw [Energy.source,← eq,add_sub_cancel_right,← mul_assoc (_ : ℂ) (-I),mul_comm _ (-I),
    inv_mul_cancel_left₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hp)]

theorem mixedLine_linear (hm : m ≠ 0) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ha : r < p+q) :
    (fun n : ℝ => abel (mixedLine (n*l) (n*m) p q r)) =O[atTop] (fun n : ℝ => n) := by
  have j (n : ℝ) (hn : 0 < n) :=
    (finite_ode (l := l) hp hq hr ha n (mul_ne_zero hn.ne' hm)).2
  choose! X Z h e k using j
  obtain ⟨x,z⟩ := endpoint_linear hr ha hs h e
  apply (((x.const_mul_left (-((p:ℂ)^2+q^2))).add
    (z.const_mul_left (-I*p*q*(p+q)))).const_mul_left (-2*I)).congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn using (k n hn).symm

/-- The bound requires no restriction on the sign of the mass index or
the relative sizes of the chemical potential and the mass. -/
theorem triangleLine_linear (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    (fun n : ℝ => abel (triangleLine (n*l) (n*m) r t u)) =O[atTop] (fun n : ℝ => n) := by
  have R := mixedLine_linear (l := l) hm ht hu hr (by linarith) (by linarith)
  have T := mixedLine_linear (l := l) hm hu hr ht (by linarith) (by linarith)
  have U := mixedLine_linear (l := l) hm hr ht hu hs (by linarith)
  apply ((R.add T).add U).congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn using
    (abel_eq (sum_finite (l := n*l) (mul_ne_zero hn.ne' hm) hr ht hu hs ar at' au)).symm

/-- Sum-frequency specialization in the large-parameter regime. -/
theorem triangleLine_bound (hm : 0 < m) (_hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    (fun n : ℝ => abel (triangleLine (n*l) (-(n*m)) r t u)) =O[atTop] (fun n : ℝ => n) := by
  simpa only [mul_neg] using triangleLine_linear (l := l) (neg_ne_zero.mpr hm.ne')
    hr ht hu hs ar at' au

end Clock.Bulk.SK
