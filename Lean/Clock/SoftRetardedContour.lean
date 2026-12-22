module
public import Clock.BDModeArcs
public import Clock.BDModeKernel
public import Mathlib.Analysis.Complex.CauchyIntegral
/-! Rotate the shifted Mellin integral in the logarithmic coordinate.
The bottom edge is the physical oscillatory contour; the top edge is
the absolutely convergent positive-radius moment. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open BD BD.Schlafli
variable (l m : ℝ)

private lemma right {w : ℂ} (h : w.im ∈ Icc (-(Real.pi/2)) 0) :
    exp w/2 ∈ rightSide := by
  have p := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h.1 (h.2.trans (by positivity))
  change 0 ≤ (exp w/2).re
  rw [div_ofNat_re,exp_re]
  positivity

private lemma strip_cont :
    ContinuousOn (radialLog l m) {w : ℂ | w.im ∈ Icc (-(Real.pi/2)) 0} := by
  intro w hw
  have n : exp w/2 ≠ 0 := div_ne_zero (exp_ne_zero _) (by norm_num)
  have s : exp w/2 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    rcases (show 0 ≤ (exp w/2).re from right hw).eq_or_lt with h|h
    · right
      intro e
      exact n (Complex.ext h.symm e)
    exact .inl h
  apply ContinuousWithinAt.mul (by fun_prop)
  exact (continuation_cont m s).comp (f := fun w : ℂ => exp w/2) (by fun_prop : ContinuousWithinAt
    (fun w : ℂ => exp w/2) {w : ℂ | w.im ∈ Icc (-(Real.pi/2)) 0} w) (fun _ hx => right hx)

private lemma strip_diff (hm : m ≠ 0) :
    DifferentiableOn ℂ (radialLog l m) {w : ℂ | w.im ∈ Ioo (-(Real.pi/2)) 0} := by
  intro w hw
  have p := Real.cos_pos_of_mem_Ioo (show w.im ∈ Ioo (-(Real.pi/2)) (Real.pi/2)
    from ⟨hw.1,hw.2.trans (by positivity)⟩)
  have q : 0 < (exp w/2).re := by rw [div_ofNat_re,exp_re]; positivity
  have r := (equation m hm q).1
  have t : DifferentiableAt ℂ (continuation m) (exp w/2) := by
    apply r.differentiableAt.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds q)]
      with z hz using (kernel_eq m hm hz).symm
  apply DifferentiableAt.differentiableWithinAt
  exact DifferentiableAt.mul (by fun_prop) (t.comp (f := fun w : ℂ => exp w/2) w (by fun_prop :
    DifferentiableAt ℂ (fun w : ℂ => exp w/2) w))

def realTime (a b : ℝ) :=
  ∫ x : ℝ in a..b, radialLog l m (x+↑(-(Real.pi/2))*I)

theorem rotate_finite (hm : m ≠ 0) (a b : ℝ) :
    realTime l m a b = (∫ x : ℝ in a..b, radialLog l m x) -
      I*circular l m b + I*circular l m a := by
  have p : -(Real.pi/2) ≤ 0 := by linarith [Real.pi_pos]
  have e := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (radialLog l m) ⟨a,-(Real.pi/2)⟩ ⟨b,0⟩
    ((strip_cont l m).mono (by
      intro w hw
      change w.im ∈ Icc _ _
      exact (uIcc_of_le p) ▸ hw.2))
    ((strip_diff l m hm).mono (by
      intro w hw
      change w.im ∈ Ioo _ _
      simpa only [min_eq_left p,max_eq_right p,mem_preimage] using hw.2))
  simp only [ofReal_zero,zero_mul,add_zero,smul_eq_mul] at e
  unfold realTime circular
  linear_combination e

private lemma radius_sub (hm : m ≠ 0) (x : ℝ) :
    |Real.exp x| • integrand (BD.a l+2) m 1 (Real.exp x) = radialLog l m x := by
  have p := Real.exp_pos x
  have h : 0 < ((Real.exp x:ℂ)/2).re := by rw [div_ofNat_re,ofReal_re]; exact half_pos p
  rw [abs_of_pos p,real_smul,integrand_eq _ _ (by norm_num) p,one_mul,radialLog,
    ← ofReal_exp,kernel_eq m hm h,cpow_def_of_ne_zero (ofReal_ne_zero.mpr p.ne'),
    ← ofReal_log p.le,Real.log_exp]
  rw [show ((x:ℂ)*((BD.a l+2)-1)) = (BD.a l+2)*x-x by ring, exp_sub,
    ofReal_exp]
  field_simp [exp_ne_zero]

lemma positive_radius (hm : m ≠ 0) :
    Integrable (fun x : ℝ => radialLog l m x) ∧
    (∫ x : ℝ, radialLog l m x) = BD.moment (BD.a l+2) m := by
  have p : 0 < (BD.a l+2).re := by norm_num [BD.a,ix]
  have i : IntegrableOn (integrand (BD.a l+2) m 1) (Ioi 0) :=
    (fubini p m (by norm_num : 0 < (1:ℂ).re)).integral_prod_right.const_mul _
  have e := tilted p m (by norm_num : 0 < (1:ℂ).re)
  have b : Real.exp '' univ = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact Real.exp_pos _
    · intro hy
      exact ⟨Real.log y,mem_univ _,Real.exp_log hy⟩
  have d (x : ℝ) (_ : x ∈ univ) : HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    (Real.hasDerivAt_exp _).hasDerivWithinAt
  rw [← b,integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ d
    Real.exp_injective.injOn] at i
  rw [← b,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ d
    Real.exp_injective.injOn,one_cpow,one_mul] at e
  simpa only [integrableOn_univ,setIntegral_univ,radius_sub l m hm] using And.intro i e

/-- The oscillatory integral at the physical boundary converges to the
ordinary radial Mellin moment after removal of the fixed rotation phase. -/
theorem rotate_limit (hm : m ≠ 0) :
    Tendsto (fun r : ℝ => realTime l m (-r) r) atTop (𝓝 (BD.moment (BD.a l+2) m)) := by
  obtain ⟨i,h⟩ := positive_radius l m hm
  obtain ⟨a,b⟩ := circular_vanish l m hm
  have j := intervalIntegral_tendsto_integral i (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have e := (j.sub (b.const_mul I)).add ((a.comp (tendsto_neg_atTop_atBot (G := ℝ))).const_mul I)
  rw [h,mul_zero,sub_zero,add_zero] at e
  exact e.congr' (.of_forall fun r => (rotate_finite l m hm (-r) r).symm)

end Clock.Bulk.SoftRetarded
