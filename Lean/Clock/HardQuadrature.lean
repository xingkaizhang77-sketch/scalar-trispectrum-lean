module
public import Clock.FiniteResponse

/-! A compact energy integral for the hard response. The left end is the
zero of the highest-derivative coefficient. The proof estimates the
primitive of the residual by a mean value bound. It does not pass a
derivative through a regulator limit. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy

def integratingFactor (m r n x : ℝ) : ℂ :=
  (↑(x^2-r^2:ℝ):ℂ)^Δ (-(n*m)) / x

def forcingWeight (m r n x : ℝ) : ℂ :=
  (↑(x^2-r^2:ℝ):ℂ)^(Δ (-(n*m))-1) / (x:ℂ)^2

def quadrature (m r a n : ℝ) (F : Wave) : ℂ :=
  (∫ x in r..a, forcingWeight m r n x * F x) / integratingFactor m r n a

variable {m r a n x : ℝ} {F f : Wave} {X : ℂ}

lemma factor_zero (m r n : ℝ) : integratingFactor m r n r = 0 := by
  rw [integratingFactor,sub_self,ofReal_zero,zero_cpow (delta_ne _),zero_div]

lemma factor_ne (m n : ℝ) (hr : 0 < r) (ha : r < a) :
    integratingFactor m r n a ≠ 0 := by
  have h : 0 < a^2-r^2 := by nlinarith
  exact div_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr h.ne')))
    (ofReal_ne_zero.mpr (hr.trans ha).ne')

lemma factor_cont (m n a : ℝ) (hr : 0 < r) :
    ContinuousOn (integratingFactor m r n) (Icc r a) := by
  have c := continuous_ofReal_cpow_const (y := Δ (-(n*m))) (by norm_num [Δ,ix])
  exact ((c.comp (show Continuous (fun x : ℝ => x^2-r^2) by fun_prop)).continuousOn).div
    continuous_ofReal.continuousOn (fun _ hx => ofReal_ne_zero.mpr (hr.trans_le hx.1).ne')

lemma weight_cont (m n a : ℝ) (hr : 0 < r) :
    ContinuousOn (forcingWeight m r n) (Icc r a) := by
  have c := continuous_ofReal_cpow_const (y := Δ (-(n*m))-1) (by norm_num [Δ,ix])
  exact ((c.comp (show Continuous (fun x : ℝ => x^2-r^2) by fun_prop)).continuousOn).div
    (continuous_ofReal.pow 2).continuousOn
    (fun _ hx => pow_ne_zero 2 (ofReal_ne_zero.mpr (hr.trans_le hx.1).ne'))

lemma quadrature_integrable (m n : ℝ) (hr : 0 < r) (ha : r ≤ a)
    (hf : ContinuousOn F (Icc r a)) :
    IntervalIntegrable (fun x => forcingWeight m r n x * F x) volume r a := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha]
  exact (weight_cont m n a hr).mul hf

/-- The derivative is taken in the open interval. At the endpoint we
need only continuity and the vanishing of the integrating factor. -/
lemma factor_deriv (m n : ℝ) (hr : 0 < r) (hx : r < x) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y => integratingFactor m r n y * f y)
      (forcingWeight m r n x * operator m r n f x) x := by
  have h : 0 < x^2-r^2 := by nlinarith
  have e := ofReal_ne_zero.mpr (hr.trans hx).ne'
  have g := (hasDerivAt_ofReal_cpow_const h.ne' (delta_ne (-(n*m)))).scomp x
    (((hasDerivAt_id' x).pow 2).sub_const (r^2))
  apply ((g.div (dreal x) e).mul hf.hasDerivAt).congr_deriv
  have u (z : ℂ) : (↑(x^2-r^2:ℝ):ℂ)^z =
      (↑(x^2-r^2:ℝ):ℂ)^(z-1) * ↑(x^2-r^2:ℝ) := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr h.ne'),cpow_one,
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr h.ne')]
  simp only [Function.comp_apply,Pi.div_apply,operator,forcingWeight,P,real_smul,Pi.pow_apply,u (Δ (-(n*m)))]
  simp only [ofReal_mul,ofReal_sub,ofReal_pow,ofReal_natCast,ofReal_one]
  field_simp
  ring

private lemma residual_bound (hr : 0 < r) (ha : r < a) (hf : ContinuousOn F (Icc r a))
    {K ε : ℝ} (hk : ∀ x ∈ Icc r a, ‖forcingWeight m r n x‖ ≤ K) (he : 0 < ε)
    (h : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x ∧ ‖operator m r n f x - F x‖ ≤ ε) :
    ‖integratingFactor m r n a * f a - (∫ x in r..a, forcingWeight m r n x * F x)‖ ≤
       K*ε*dist a r := by
  let g := fun x => forcingWeight m r n x * F x
  let H := fun x => integratingFactor m r n x * f x - ∫ t in r..x, g t
  have cg : ContinuousOn g (Icc r a) := (weight_cont m n a hr).mul hf
  have cp : ContinuousOn (fun x => ∫ t in r..x, g t) (Icc r a) := by
    rw [← uIcc_of_le ha.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ha.le]
    exact cg.integrableOn_compact isCompact_Icc
  have ch : ContinuousOn H (Icc r a) :=
    ((factor_cont m n a hr).mul
      (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)).sub cp
  let d := fun x => forcingWeight m r n x * (operator m r n f x - F x)
  have dh (x : ℝ) (hx : x ∈ Ioo r a) : HasDerivWithinAt H (d x) (Ioo r a) x := by
    have i : IntervalIntegrable g volume r x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact cg.mono (Icc_subset_Icc_right hx.2.le)
    have p := intervalIntegral.integral_hasDerivAt_right i
      ((cg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cg.continuousAt (Icc_mem_nhds hx.1 hx.2))
    unfold d
    rw [mul_sub]
    exact ((factor_deriv m n hr hx.1 (h x (Ioo_subset_Icc_self hx)).1).sub p).hasDerivWithinAt
  have kp := (norm_nonneg _).trans (hk r (left_mem_Icc.mpr ha.le))
  let B : NNReal := ⟨K*ε,mul_nonneg kp he.le⟩
  have L : LipschitzOnWith B H (Ioo r a) := by
    apply (convex_Ioo r a).lipschitzOnWith_of_nnNorm_hasDerivWithin_le dh
    intro x hx
    have j := Ioo_subset_Icc_self hx
    change ‖d x‖ ≤ K*ε
    unfold d
    rw [norm_mul]
    exact mul_le_mul (hk x j) (h x j).2 (norm_nonneg _) kp
  have M : LipschitzOnWith B H (Icc r a) := by
    rw [← closure_Ioo ha.ne]
    exact L.closure (by rw [closure_Ioo ha.ne]; exact ch)
  have z := M.dist_le_mul a (right_mem_Icc.mpr ha.le) r (left_mem_Icc.mpr ha.le)
  rw [dist_eq_norm] at z
  change _ ≤ K*ε*dist a r at z
  simpa only [H,g,factor_zero,zero_mul,intervalIntegral.integral_same,sub_zero] using z

/-- The unique endpoint selected by regularity at the folded end. No
value for the solution or its derivative there is prescribed. -/
theorem Closure.quadrature (u : Closure m r a n F X) (hr : 0 < r) (ha : r < a)
    (hf : ContinuousOn F (Icc r a)) : X = Energy.quadrature m r a n F := by
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn (weight_cont m n a hr)
  rw [Energy.quadrature,eq_div_iff (factor_ne m n hr ha),mul_comm]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have b := (h.const_mul ‖integratingFactor m r n a‖).add ((h.const_mul K).mul_const (dist a r))
  rw [mul_zero,mul_zero,zero_mul,add_zero] at b
  apply ge_of_tendsto b
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨f,j,t⟩ := u ε he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (integratingFactor m r n a * f a) _).trans
  refine add_le_add ?_ (residual_bound hr ha hf hk he t)
  rw [← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left j (norm_nonneg _)

lemma source_cont (w n a : ℝ) (B : ℂ) (hr : 0 < r) :
    ContinuousOn (source w r n B) (Icc r a) := by
  have c : ContinuousOn (fun x : ℝ => ((x:ℂ)+r)^(-s (n*w))) (Icc r a) := by
    apply (continuous_ofReal.add continuous_const).continuousOn.cpow_const
    intro x hx
    apply mem_slitPlane_iff.mpr
    exact .inl (by simpa using add_pos (hr.trans_le hx.1) hr)
  have e : ContinuousOn (fun x : ℝ => A r x) (Icc r a) :=
    (continuous_id.mul continuous_const).continuousOn.div
      ((continuous_id.add continuous_const).pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (add_pos (hr.trans_le hx.1) hr).ne')
  exact (continuousOn_const.mul c).mul (continuousOn_const.add (continuous_ofReal.comp_continuousOn e))

end Clock.Bulk.Energy

namespace Clock.Bulk.SK
open Energy

def mixedQuadrature (l m p q r : ℝ) : ℂ :=
  let a := p+q
  let F := Energy.source (l-m) r 1 (pref (l-m) p q r)
  let X := quadrature m r a 1 F
  let Z := (F a - (2*(a:ℂ)^2*Δ (-m)-((a:ℂ)^2-r^2))*X)/(-I*P r a)
  (-2)*I*responseY p q X Z

theorem mixedLine_quadrature (l : ℝ) {m p q r : ℝ} (hm : m ≠ 0)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : r < p+q) :
    abel (mixedLine l m p q r) = mixedQuadrature l m p q r := by
  obtain ⟨X,Z,h,e,j⟩ := (finite_ode (l := l) hp hq hr ha 1 (by simpa using hm : 1*m ≠ 0)).2
  have k := h.quadrature hr ha (source_cont _ _ _ _ hr)
  let a := p+q
  have hn : (P r a:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (hr.trans ha) (sub_pos.mpr (by nlinarith))).ne'
  simp only [one_mul] at j k
  rw [j,mixedQuadrature]
  unfold Endpoint at e
  simp only [one_mul] at e
  rw [← k]
  rw [Energy.source, one_mul,← e,add_sub_cancel_right]
  have v : ((P r a:ℂ)*(-I*Z))/(-I*P r a) = Z := by field_simp
  rw [v]

def triangleQuadrature (l m r t u : ℝ) : ℂ :=
  mixedQuadrature l m t u r + mixedQuadrature l m u r t + mixedQuadrature l m r t u

/-- All three placements for the hard vertex at either sign of the mass
index. The integration intervals are finite and the weights continuous. -/
theorem triangleLine_quadrature (l : ℝ) {m r t u : ℝ} (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    abel (triangleLine l m r t u) = triangleQuadrature l m r t u := by
  rw [abel_eq (sum_finite hm hr ht hu hs ar at' au),triangleQuadrature,
    mixedLine_quadrature l hm ht hu hr (by linarith),
    mixedLine_quadrature l hm hu hr ht (by linarith),
    mixedLine_quadrature l hm hr ht hu (by linarith)]

end Clock.Bulk.SK
