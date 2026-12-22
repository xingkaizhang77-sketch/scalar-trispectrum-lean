module
public import Clock.HardStability
/-! The value of the regular solution at an interior energy is continuous
in the uniform norm of the forcing, for both stages of the Abel limit. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn
variable {m r a n : ℝ}
lemma Closure.exact {f : Wave} (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x) :
    Closure m r a n (operator m r n f) (f a) := by
  intro ε h
  exact ⟨f,by simpa using h.le,fun x hx => ⟨hf x hx,by simpa using h.le⟩⟩

lemma comparison (hr : 0 < r) (ha : r ≤ a) (f g : Wave) {K : ℝ}
    (h : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
      ‖operator m r n f x - operator m r n g x‖ ≤ K) :
    r^2 * ‖f a - g a‖ ≤ K := by
  let V : Wave := fun x => 2*(x:ℂ)^2*Δ (-(n*m))-((x:ℂ)^2-r^2)
  apply control (P := P r) (V := V) (f := f-g) ha (by positivity)
    (by simp [P]) (fun x hx => (h x hx).1.sub (h x hx).2.1)
  intro x hx
  have hx' := hr.trans_le hx.1
  refine ⟨mul_nonneg hx'.le (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hx.1 _)),?_,?_⟩
  · simp [V,Δ,ix,mul_re,mul_im,pow_two]
    nlinarith
  obtain ⟨df,dg,hb⟩ := h x hx
  rw [(df.hasDerivAt.sub dg.hasDerivAt).deriv,Pi.sub_apply]
  convert hb using 2
  unfold V operator
  ring

lemma Closure.bound (hr : 0 < r) (ha : r ≤ a) {F G : Wave} {X Y : ℂ} {K : ℝ}
    (u : Closure m r a n F X) (v : Closure m r a n G Y)
    (h : ∀ x ∈ Icc r a, ‖F x-G x‖ ≤ K) :
    r^2*‖X-Y‖ ≤ K := by
  apply le_of_forall_pos_le_add
  intro δ hd
  let ε := δ/(2+2*r^2)
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨f,hf,df⟩ := u ε e
  obtain ⟨g,hg,dg⟩ := v ε e
  have k : r^2 * ‖f a - g a‖ ≤ ε+K+ε := by
    apply comparison (m := m) (n := n) hr ha
    intro x hx
    refine ⟨(df x hx).1,(dg x hx).1,?_⟩
    have t := dist_triangle4 (operator m r n f x) (F x) (G x) (operator m r n g x)
    rw [dist_comm (G x)] at t
    simp only [dist_eq_norm] at t
    exact t.trans (add_le_add (add_le_add (df x hx).2 (h x hx)) (dg x hx).2)
  have t := dist_triangle4 X (f a) (g a) Y
  rw [dist_comm X (f a)] at t
  simp only [dist_eq_norm] at t
  have j := mul_le_mul_of_nonneg_left (t.trans (add_le_add (add_le_add hf le_rfl) hg)) (sq_nonneg r)
  have q : ε*(2+2*r^2)=δ := by unfold ε;field_simp
  linarith

lemma Closure.limit (hr : 0 < r) (ha : r ≤ a)
    {F : ℝ → Wave} {G : Wave} {X : Wave}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Closure m r a n (F t) (X t))
    (k : TendstoUniformlyOn F G (𝓝[>] 0) (Icc r a)) :
    ∃ Y, Tendsto X (𝓝[>] 0) (𝓝 Y) ∧ Closure m r a n G Y := by
  have c : Cauchy (map X (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    let δ := r^2*ε/3
    have j := h.and ((Metric.tendstoUniformlyOn_iff.mp k) δ (by unfold δ; positivity))
    refine ⟨X '' {t | Closure m r a n (F t) (X t) ∧
      ∀ x ∈ Icc r a, dist (G x) (F t x) < δ},?_,?_⟩
    · exact mem_map.mpr (j.mono (fun t ht => ⟨t,ht,rfl⟩))
    rintro _ ⟨t,⟨ht,gt⟩,rfl⟩ _ ⟨u,⟨hu,gu⟩,rfl⟩
    have v : r^2*‖X t-X u‖ ≤ δ+δ := by
      apply Closure.bound hr ha ht hu
      intro x hx
      rw [← dist_eq_norm]
      exact (dist_triangle_left _ _ _).trans (add_le_add (gt x hx).le (gu x hx).le)
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
    unfold δ at v
    linarith [show 0 < r^2*ε by positivity]
  obtain ⟨Y,hy⟩ := CompleteSpace.complete c
  refine ⟨Y,hy,?_⟩
  intro ε he
  have p := half_pos he
  obtain ⟨t,⟨ht,gt⟩,zt⟩ := ((h.and (Metric.tendstoUniformlyOn_iff.mp k (ε/2) p)).and
    (Metric.tendsto_nhds.mp (show Tendsto X _ (𝓝 Y) from hy) _ p)).exists
  obtain ⟨f,hf,df⟩ := ht _ p
  refine ⟨f,?_,fun x hx => ⟨(df x hx).1,?_⟩⟩
  · rw [dist_eq_norm] at zt
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a) (X t) Y]
  · have u := gt x hx
    rw [dist_comm,dist_eq_norm] at u
    linarith [(df x hx).2,norm_sub_le_norm_sub_add_norm_sub (operator m r n f x) (F t x) (G x)]

private def solveZ (m r a n : ℝ) (K X : ℂ) :=
  (K - (2*(a:ℂ)^2*Δ (-(n*m))-((a:ℂ)^2-r^2))*X)/(-I*P r a)

theorem stable_endpoint (hr : 0 < r) (ha : r < a) {M Z : ℝ → ℝ → Wave} {F : Wave}
    (h : Stable r a (fun e t => operator m r n (M e t)) F)
    (d : ∀ e t : ℝ, 0 < e → 0 < t → t < 1 → ∀ x ∈ Icc r a,
      HasDerivAt (M e t) (-I*Z e t x) x) :
    ∃ X W : ℂ, Evaluates (fun e t => M e t a) X ∧ Evaluates (fun e t => Z e t a) W ∧
      Closure m r a n F X ∧
      P r a*(-I*W)+(2*(a:ℂ)^2*Δ (-(n*m))-((a:ℂ)^2-r^2))*X = F a := by
  obtain ⟨J,hj,gj⟩ := h
  have first (e : ℝ) (he : 0 < e) : ∃ X, Tendsto (fun t => M e t a) (𝓝[>] 0) (𝓝 X) ∧
      Closure m r a n (J e) X := by
    refine Closure.limit hr ha.le ?_ (hj e he)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with t ht hs
    exact Closure.exact (fun x hx => (d e t he ht hs x hx).differentiableAt)
  choose! X hX kX using first
  obtain ⟨Y,hy,ky⟩ := Closure.limit hr ha.le
    (X := X) (by filter_upwards [self_mem_nhdsWithin] with e he using kX e he) gj
  have hp : (P r a:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (hr.trans ha) (sub_pos.mpr (by nlinarith))).ne'
  have ca : Continuous (fun t : ℂ × ℂ => solveZ m r a n t.1 t.2) := by unfold solveZ;fun_prop
  have xa : a ∈ Icc r a := right_mem_Icc.mpr ha.le
  refine ⟨Y,solveZ m r a n (F a) Y,⟨X,hX,hy⟩,?_,ky,?_⟩
  · refine ⟨fun e => solveZ m r a n (J e a) (X e),fun e he => ?_,
      ca.continuousAt.tendsto.comp ((gj.tendsto_at xa).prodMk_nhds hy)⟩
    apply (ca.continuousAt.tendsto.comp
      (((hj e he).tendsto_at xa).prodMk_nhds (hX e he))).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with t ht hs
    change solveZ m r a n (operator m r n (M e t) a) (M e t a) = Z e t a
    rw [solveZ,operator,(d e t he ht hs a xa).deriv,add_sub_cancel_right]
    field_simp
  · unfold solveZ
    field_simp
    ring
end Clock.Bulk.Energy
