module
public import Clock.InitialAbel
/-! Uniform bounds and products of the envelopes of the two incoming frequencies. -/
open Complex Filter Set Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial

private lemma global_bound {f : Wave} (n : ℕ)
    (hc : ContinuousOn f (Ici 1)) (h : f =O[atTop] fun t : ℝ => (t^n)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C/t^n := by
  obtain ⟨B,hB,b⟩ := h.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.mp b.bound
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc.norm.mul (continuousOn_id.pow n)).mono (Icc_subset_Ici_self : Icc 1 a ⊆ Ici 1))
  refine ⟨max B D,hB.trans_le (le_max_left _ _),?_⟩
  intro t ht
  have p := zero_lt_one.trans_le ht
  rcases le_total a t with h|h
  · have hh := ha t h
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (t^n)⁻¹),← div_eq_mul_inv] at hh
    exact hh.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply (le_div_iff₀ (by positivity : 0 < t^n)).mpr
    exact (le_abs_self _).trans ((hD t ⟨ht,h⟩).trans (le_max_right _ _))

def FastFamily (r a : ℝ) (F : ℝ → Wave) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc r a, Fast K (F x)

def SlowFamily (r a : ℝ) (F : ℝ → Wave) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc r a, Slow K (F x)

variable {r a : ℝ} {F G : ℝ → Wave}

theorem FastFamily.add (h : FastFamily r a F) (k : FastFamily r a G) :
    FastFamily r a (fun x t => F x t + G x t) := by
  obtain ⟨A,hA,u⟩ := h
  obtain ⟨B,hB,v⟩ := k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x hx t ht
  obtain ⟨a₁,a₂,a₃⟩ := u x hx t ht
  obtain ⟨b₁,b₂,b₃⟩ := v x hx t ht
  refine ⟨(norm_add_le _ _).trans (add_le_add a₁ b₁),a₂.add b₂,?_⟩
  erw [(a₂.hasDerivAt.add b₂.hasDerivAt).deriv, add_div]
  exact (norm_add_le _ _).trans (add_le_add a₃ b₃)

theorem SlowFamily.add (h : SlowFamily r a F) (k : SlowFamily r a G) :
    SlowFamily r a (fun x t => F x t + G x t) := by
  obtain ⟨A,hA,u⟩ := h
  obtain ⟨B,hB,v⟩ := k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x hx t ht
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add (u x hx t ht) (v x hx t ht))

theorem FastFamily.mul (h : FastFamily r a F) (k : FastFamily r a G) :
    FastFamily r a (fun x t => F x t * G x t) := by
  obtain ⟨A,hA,u⟩ := h
  obtain ⟨B,hB,v⟩ := k
  refine ⟨A*B+A*B,by positivity,?_⟩
  intro x hx t ht
  obtain ⟨a₁,a₂,a₃⟩ := u x hx t ht
  obtain ⟨b₁,b₂,b₃⟩ := v x hx t ht
  refine ⟨?_,a₂.mul b₂,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul a₁ b₁ (norm_nonneg _) hA).trans (le_add_of_nonneg_right (by positivity))
  · erw [(a₂.hasDerivAt.mul b₂.hasDerivAt).deriv,add_div]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    simpa only [div_mul_eq_mul_div,mul_div_assoc'] using
      add_le_add (mul_le_mul a₃ b₁ (norm_nonneg _) (by positivity))
        (mul_le_mul a₁ b₃ (norm_nonneg _) hA)

theorem FastFamily.slow_mul (h : FastFamily r a F) (k : SlowFamily r a G) :
    SlowFamily r a (fun x t => F x t * G x t) := by
  obtain ⟨A,hA,u⟩ := h
  obtain ⟨B,hB,v⟩ := k
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro x hx t ht
  rw [norm_mul,mul_div_assoc]
  exact mul_le_mul (u x hx t ht).1 (v x hx t ht) (norm_nonneg _) hA

theorem SlowFamily.mul_fast (h : SlowFamily r a F) (k : FastFamily r a G) :
    SlowFamily r a (fun x t => F x t * G x t) := by
  simpa only [mul_comm] using k.slow_mul h

theorem FastFamily.const (f : ℝ → ℂ) (hf : Continuous f) :
    FastFamily r a (fun x _ => f x) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc r a))
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx t _
  refine ⟨(hB x hx).trans (le_max_left _ _),differentiableAt_const _,?_⟩
  rw [deriv_const',norm_zero]
  exact div_nonneg (le_max_right _ _) (sq_nonneg _)

theorem FastFamily.inv : FastFamily r a (fun _ T => (T:ℂ)⁻¹) := by
  refine ⟨1,zero_le_one,?_⟩
  intro x _ t ht
  have p := zero_lt_one.trans_le ht
  have d := (dreal t).inv (ofReal_ne_zero.mpr p.ne')
  refine ⟨?_,d.differentiableAt,?_⟩
  · rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact inv_le_one_of_one_le₀ ht
  · erw [d.deriv]
    simp

theorem FastFamily.of_bound {f : Wave}
    (hF : f =O[atTop] fun _ => (1:ℝ)) (hd : deriv f =O[atTop] fun t => (t^2)⁻¹)
    (hc : ContDiffOn ℝ 1 f (Ioi 0)) : FastFamily r a (fun _ => f) := by
  have s : Ici (1:ℝ) ⊆ Ioi 0 := Ici_subset_Ioi.mpr zero_lt_one
  obtain ⟨A,hA,u⟩ := global_bound 0 (hc.continuousOn.mono s) (by simpa using hF)
  obtain ⟨B,_,v⟩ := global_bound 2 ((hc.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono s) hd
  refine ⟨max A B,hA.le.trans (le_max_left _ _),?_⟩
  intro _ _ t ht
  refine ⟨?_,(hc.differentiableOn_one t (s ht)).differentiableAt (Ioi_mem_nhds (s ht)),?_⟩
  · simpa using (u t ht).trans (div_le_div_of_nonneg_right (le_max_left A B) (by positivity))
  · exact (v t ht).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem SlowFamily.of_bound {f : Wave} (hF : f =O[atTop] fun t => (t^2)⁻¹)
    (hc : ContinuousOn f (Ioi 0)) : SlowFamily r a (fun _ => f) := by
  obtain ⟨A,hA,u⟩ := global_bound 2 (hc.mono (Ici_subset_Ioi.mpr zero_lt_one)) hF
  exact ⟨A,hA.le,fun _ _ => u⟩

end Clock.Bulk.SK.Initial
