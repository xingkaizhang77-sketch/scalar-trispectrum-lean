module
public import MWZ.BDOrderBCRay
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}


lemma Grade.primitive_bound (h : Grade a F r) : Grade a (prim F) (max 0 r) := by
  have H := h.mono (le_max_right 0 _)
  refine ⟨fun z => (primitive H.diff z).differentiableAt,?_⟩
  intro d hd
  obtain ⟨θ,A,N,p,j,n,b⟩ := H.bound d hd
  let r' := max 0 r+d
  have e : 0≤r' := add_nonneg (le_max_left _ _) hd.le
  refine ⟨θ,A+1,N+1,p,j,by linarith,?_⟩
  intro x hx y hy
  have v : ‖prim F (pt a x y)-prim F x‖ ≤ Real.exp (A+N*x+r'*Real.exp x*y) := by
    rw [←pt_zero a x]
    refine join_bound h.diff le_rfl hy.1 (hy.2.trans j) ?_
    intro z hz
    exact (b x hx z ⟨hz.1,hz.2.trans hy.2⟩).trans (Real.exp_le_exp.mpr (by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (by positivity))))
  have u : ‖prim F x‖ ≤ Real.exp (A+N*x+x) := by
    have l : (∫ t in (0:ℝ)..x, F (pt a t 0)) = prim F x := by
      rw [along h.diff,pt_zero,pt_zero,ofReal_zero,LogPlane.zero h.diff,sub_zero]
    rw [←l,Real.exp_add]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=Real.exp (A+N*x)) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le hx] at ht
      apply (b t ht.1.le 0 ⟨le_rfl,p.le⟩).trans
      rw [mul_zero,add_zero]
      gcongr
      exact ht.2
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [sub_zero,abs_of_nonneg hx]
    linarith [Real.add_one_le_exp x]
  apply ((norm_le_norm_sub_add _ (prim F x)).trans (add_le_add v u)).trans
  change _ ≤ Real.exp (A+1+(N+1)*x+r'*Real.exp x*y)
  rw [show A+1+(N+1)*x+r'*Real.exp x*y=A+(N+1)*x+r'*Real.exp x*y+1 by ring]
  apply logsum
  · linarith
  linarith [mul_nonneg (mul_nonneg e (Real.exp_pos x).le) hy.1]

/-- In a comparison only. The BD integrand itself contains no switch. -/
def shift (e : ℝ) (F : Hol) (w : ℂ) := exp (e*eta w) * (1-e*eta w) * F w

lemma switch_diff (df : Differentiable ℂ F) (e : ℝ) : Differentiable ℂ (shift e F) := by
  unfold shift eta; exact Differentiable.mul (by fun_prop) df

lemma shift_zero (F : Hol) : shift 0 F = F := by funext; simp [shift]

lemma shift_real (F : Hol) (e : ℝ) (hx : x<0) :
    shift e F (edge x) = damping e (-x)*F (edge x) := by
  simp [shift,damping,edge_eta hx,sub_eq_add_neg]

lemma shift_bound {e : ℝ} (he : e∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hx : 0≤x) :
    ‖shift e F (pt a x y)‖ ≤ Real.exp (1+x-e/4*Real.exp x) * ‖F (pt a x y)‖ := by
  have l : 1/4 ≤ Real.cos y := by
    have d := (abs_le.mp (Real.cos_bound (show |y|≤1 by rw [abs_of_nonneg hy.1]; exact hy.2))).1
    rw [abs_of_nonneg hy.1] at d
    nlinarith [sq_nonneg y,pow_le_pow_of_le_one hy.1 hy.2 (show 2≤4 by decide),
      pow_le_one₀ hy.1 hy.2 (n:=2),sq_nonneg (y^2-1)]
  have t : (e*eta (pt a x y)).re ≤ -(e/4*Real.exp x) := by
    cases a <;> simp [eta,coord,tangent,exp_re] <;>
      linarith [mul_le_mul_of_nonneg_left l (mul_nonneg he.1 (Real.exp_pos x).le)]
  have z : ‖1-e*eta (pt a x y)‖ ≤ Real.exp (1+x) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_one,eta,norm_neg,norm_exp,pt_re,norm_real,Real.norm_eq_abs,
      abs_of_nonneg he.1,Real.exp_add]
    linarith [Real.one_le_exp_iff.mpr hx,mul_le_mul_of_nonneg_right he.2 (Real.exp_pos x).le,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos x).le]
  rw [shift,norm_mul,norm_mul,norm_exp,sub_eq_neg_add (1+x),Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr t) z (norm_nonneg _)
    (Real.exp_pos _).le) (norm_nonneg _)

variable {C N : ℝ}

lemma Falls.switched (h : Falls a F θ C N r) (p : θ≤1) {e : ℝ} (he : e∈Icc (0:ℝ) 1) :
    Falls a (shift e F) θ (C+1) (N+1) r := by
  intro x hx y hy
  apply ((shift_bound he ⟨hy.1,hy.2.trans p⟩ hx).trans (mul_le_mul_of_nonneg_left
    (h x hx y hy) (Real.exp_pos _).le)).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg he.1 (Real.exp_pos x).le]

lemma Falls.toReal (h : Falls a F θ C N r) (df : Differentiable ℂ F)
    (k : r<0) (j : θ≤1) (p : 0<θ) {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    Tendsto (fun x : ℝ => prim (shift e F) x) atTop (𝓝 (End a (shift e F) θ)) := by
  have u := switch_diff df e
  obtain ⟨_,b⟩ := (h.switched j ⟨he.1.le,he.2⟩).bound k p le_rfl
  obtain ⟨K,d⟩ := absorb (1+C) (1+N) (show 0<e/4 by linarith [he.1])
  have q : Tendsto (fun x : ℝ => prim (shift e F) (pt a x θ)-prim (shift e F) x)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun x => Real.exp K*Real.exp (-x)) atTop (𝓝 0) by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp K))
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [←pt_zero a x]
    apply join_bound u le_rfl p.le j
    intro y hy
    apply ((shift_bound ⟨he.1.le,he.2⟩ ⟨hy.1,hy.2.trans j⟩ hx).trans
      (mul_le_mul_of_nonneg_left (h x hx y hy) (Real.exp_pos _).le)).trans
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith [d x hx,mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg k.le (Real.exp_pos x).le) hy.1]
  simpa only [sub_zero,sub_sub_cancel] using ((flight u b).2.1.sub q)

lemma prim_cont (df : Differentiable ℂ F) (z : ℂ) :
    Continuous (fun e => prim (shift e F) z) := by
  let H := fun (e t : ℝ) => z * shift e F (t*z)
  have f : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H shift eta
    apply Continuous.mul continuous_const
    exact Continuous.mul (by fun_prop) (df.continuous.comp (by fun_prop))
  have j : Continuous (fun e => ∫ t in (0:ℝ)..1, H e t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f continuous_const
  apply j.congr
  intro e
  have h := switch_diff df e
  have k : Continuous (H e) := f.comp (continuous_const.prodMk continuous_id)
  have t : (∫ t in (0:ℝ)..1, H e t) = prim (shift e F) (↑(1:ℝ)*z) -
      prim (shift e F) (↑(0:ℝ)*z) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => prim (shift e F) (t*z))
      ?_ (k.intervalIntegrable _ _)
    intro t _
    apply ((primitive h _).comp t ((dreal t).mul_const z)).congr_deriv
    unfold H;ring
  simpa [LogPlane.zero h] using t

lemma Falls.release (h : Falls a F θ C N r) (df : Differentiable ℂ F)
    (k : r<0) (j : θ≤1) (p : 0<θ) :
    Tendsto (fun e => End a (shift e F) θ) pos0 (𝓝 (bd a F)) := by
  obtain ⟨K,b⟩ := absorb (C+1) (N+1) (mul_pos (neg_pos.mpr k) p)
  have z := ((prim_cont df (pt a 0 θ)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [shift_zero] at z
  rw [h.endpoint df k j p]
  refine z.add (tendsto_integral_filter_of_dominated_convergence
    (fun x => Real.exp K * Real.exp (-x)) ?_ ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp K)) ?_)
  · filter_upwards with e
    exact ((switch_diff df e).continuous.comp
      (show Continuous (fun t => pt a t θ) by simp_rw [coord];fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    apply ((h.switched j ⟨he.1.le,he.2.le⟩) x (mem_Ioi.mp hx).le θ ⟨p.le,le_rfl⟩).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [b x (mem_Ioi.mp hx).le]
  filter_upwards with x
  have c : Continuous (fun e => shift e F (pt a x θ)) := by unfold shift;exact Continuous.mul (by fun_prop) continuous_const
  simpa only [shift_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

end MWZ.BDOrderBC
