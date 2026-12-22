module
public import Clock.BDMode
public import Clock.SoftTime
/-! Match the compactified Schläfli kernel already used in the mixed
vertex to the outgoing-mode calculation, at every positive Abel tilt. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

def compact (m : ℝ) (z : ℂ) (u : ℝ) :=
  weight m u * exp (-(↑((scale u)⁻¹)*z))

private def sub (t : ℝ) := t/(1+t)
private def jac (t : ℝ) := 1/(1+t)^2

private lemma jacobian (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) :
    HasDerivWithinAt sub (jac t) (Ioi 1) t := by
  have h := zero_lt_one.trans (mem_Ioi.mp ht)
  apply HasDerivAt.hasDerivWithinAt
  apply ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by positivity)).congr_deriv
  unfold jac
  ring

private lemma injective : InjOn sub (Ioi 1) := by
  intro a ha b hb e
  have p := zero_lt_one.trans ha
  have q := zero_lt_one.trans hb
  unfold sub at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  linarith

private lemma image_sub : sub '' Ioi 1 = Ioo (1/2:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have a := mem_Ioi.mp ht
    have h : 0 < 1+t := by linarith
    exact ⟨(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩
  · rintro ⟨ha,hb⟩
    have h := sub_pos.mpr hb
    refine ⟨x/(1-x),(lt_div_iff₀ h).mpr (by linarith),?_⟩
    unfold sub
    rw [show 1+x/(1-x)=1/(1-x) by field_simp;ring]
    field_simp

variable (m : ℝ) {z : ℂ}

private lemma weight_sub {t : ℝ} (ht : 0 < t) :
    (jac t:ℂ)*weight m (sub t) = (t:ℂ)^(ix m-1) := by
  have u : 0 < 1+t := by positivity
  have hu := ofReal_ne_zero.mpr u.ne'
  have a := ofReal_ne_zero.mpr ht.ne'
  have b : 1+(t:ℂ) ≠ 0 := by simpa using hu
  have h : ((↑(1+t:ℝ)):ℂ)^ix m ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu)
  rw [weight,sub,ofReal_div,show 1-(t:ℂ)/↑(1+t:ℝ)=↑(1:ℝ)/↑(1+t:ℝ) by
    push_cast;field_simp;ring,div_cpow_ofReal_nonneg ht.le u.le,
    div_cpow_ofReal_nonneg zero_le_one u.le,ofReal_one,one_cpow,
    cpow_sub _ _ hu,cpow_sub _ _ hu,cpow_one,cpow_neg,jac,ofReal_div,ofReal_pow,ofReal_one]
  field_simp

private lemma compact_sub {t : ℝ} (ht : 1 < t) (z : ℂ) :
    |jac t| • compact m z (sub t) =
      exp (-z) * (InIn.M (ix m) (z/2) t * exp (-(z/2)/t)) := by
  have p := zero_lt_one.trans ht
  have h : 0 < jac t := by unfold jac; positivity
  rw [abs_of_pos h,real_smul,compact,← mul_assoc,weight_sub m p,InIn.M]
  have a : -(↑((scale (sub t))⁻¹)*z) = -z + (-(z/2*t)+ -(z/2)/(t:ℂ)) := by
    have tp := ofReal_ne_zero.mpr p.ne'
    have hp : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+t ≠ 0)
    unfold scale sub
    push_cast
    rw [show 1-(t:ℂ)/(1+t)=1/(1+t) by field_simp;ring]
    field_simp
    ring
  rw [a,exp_add,exp_add]
  ring

lemma int_half (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => InIn.M (ix m) z t * exp (-z/t)) (Ioi 1) := by
  apply (upper_integrable m hz).norm.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ((InIn.Mcont _ _).mono (Ioi_subset_Ioi zero_le_one)).mul
    exact (continuousOn_const.div continuous_ofReal.continuousOn
      (fun _ hx => ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne')).cexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,norm_exp]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.exp_le_one_iff,div_ofReal_re,neg_re]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (zero_lt_one.trans ht).le

private lemma right (hz : 0 < z.re) :
    IntegrableOn (compact m z) (Ioo (1/2:ℝ) 1) ∧
    (∫ t in Ioo (1/2:ℝ) 1, compact m z t) = exp (-z)*half m (z/2) := by
  rw [← image_sub,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    jacobian injective,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi jacobian injective]
  constructor
  · exact ((int_half m (z := z/2) (by simpa using half_pos hz)).const_mul (exp (-z))).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => (compact_sub m ht z).symm)
  · rw [half,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => compact_sub m ht z)

private lemma reflection {t : ℝ} (z : ℂ) : compact m z (1-t) = compact (-m) z t := by
  rw [compact,compact,weight,weight,scale,scale,show ix (-m) = -ix m by simp [ix]]
  simp only [sub_sub_cancel,ofReal_sub,ofReal_one,neg_neg]
  rw [show 2*(1-t)*t=2*t*(1-t) by ring]
  ring

private lemma reflected : (fun t : ℝ => 1-t) '' Ioo (1/2:ℝ) 1 = Ioo 0 (1/2) := by
  ext t
  constructor
  · rintro ⟨x,⟨a,b⟩,rfl⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨1-t,⟨by linarith,by linarith⟩,by simp⟩

private lemma left (hz : 0 < z.re) :
    IntegrableOn (compact m z) (Ioo (0:ℝ) (1/2)) ∧
    (∫ t in Ioo (0:ℝ) (1/2), compact m z t) = exp (-z)*half (-m) (z/2) := by
  have d : ∀ t ∈ Ioo (1/2:ℝ) 1, HasDerivWithinAt (fun x : ℝ => 1-x) (-1) (Ioo (1/2) 1) t :=
    fun t _ => ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  have i : InjOn (fun t : ℝ => 1-t) (Ioo (1/2) 1) := fun _ _ _ _ e => by linarith
  rw [← reflected,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (f' := fun _ => -1) d i,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (f' := fun _ => -1) d i]
  simpa only [abs_neg,abs_one,one_smul,reflection] using right (-m) hz

theorem compact_eq (hz : 0 < z.re) :
    (1/2:ℂ)*(∫ t in Ioo (0:ℝ) 1, compact m z t) = exp (-z)*kernel m (z/2) := by
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have q : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨a,b⟩ := left m hz
  obtain ⟨c,d⟩ := right m hz
  rw [← integral_Ioc_eq_integral_Ioo,← Ioc_union_Ioc_eq_Ioc p q,
    setIntegral_union (s := Ioc (0:ℝ) (1/2)) (t := Ioc (1/2:ℝ) 1) (disjoint_left.mpr fun x hx h => (not_lt_of_ge hx.2 h.1))
      measurableSet_Ioc ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr a)
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr c),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,b,d,kernel]
  ring

theorem integrand_eq (s : ℂ) (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) :
    integrand s m z x = (x:ℂ)^(s-1) * exp (-(z*x))*kernel m (z*x/2) := by
  rw [mul_assoc,← compact_eq m (z := z*x) (by simpa using mul_pos hz hx),
    integrand,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  simp only [ker,InIn.M,compact,mul_assoc]
  ring
end Clock.BD.Schlafli
