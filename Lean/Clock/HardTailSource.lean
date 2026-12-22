module
public import Clock.HardTail
/-! Real-time Abel values of the forcing terms in the adjoint equations.
For a signed order k ≥ 2 there is no late-time finite-part subtraction.
The tilt acts on the plane-wave polynomial, as in the hard contact vertex. -/
open Complex MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

def sourceKernel (w : ℝ) (r : ℂ) (k : ℕ) (z : ℂ) : Wave :=
  fun x => InIn.M (s w) z x * ((-I*z*x)^k*(1+r*z*x))

def sourceCut (w : ℝ) (p q r : ℂ) (k : ℕ) (a b : ℝ) (e : ℝ) :=
  ((∫ x in a..b, sourceKernel w r k (tilt (-I) e) x) -
   (∫ x in a..b, sourceKernel w r k (tilt I e) x))/(r*p*q)

def sourceTime (w : ℝ) (p q r : ℂ) (k : ℕ) : InIn.Reg :=
  fun e a => sourceCut w p q r k a a⁻¹ e

def sourceValue (w : ℝ) (p q r : ℂ) (k : ℕ) :=
  2 * Complex.sinh (angle w) * (-I)^k * Gamma (s w+k) * (1+r*(s w+k)) / (r*p*q)

variable {p q r : ℝ} (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)

private lemma powers (l m x : ℝ) (hx : 0 < x) :
    (-1/((↑(-x:ℝ)):ℂ))^4 * power (ix l) (-x) * power (Δ m) (-x) =
      (x:ℂ)^(s (l+m)-1) := by
  have hn := ofReal_ne_zero.mpr hx.ne'
  rw [show s (l+m)-1=ix l+Δ m-↑(4:ℕ) by unfold s Δ ix; push_cast; ring,
    cpow_sub _ _ hn,cpow_add _ _ hn,cpow_natCast,power,power,neg_neg,ofReal_neg]
  field_simp

include hp in
private lemma planes (x : ℝ) (u : ℂ) :
    exp (-I*r*u*(-(x:ℂ))) * exp (-I*p*u*(-(x:ℂ))) * exp (-I*q*u*(-(x:ℂ))) =
      exp (-((-I*u)*x)) := by
  rw [← exp_add,← exp_add]
  congr 1
  have e : (p:ℂ)+q+r=1 := by exact_mod_cast hp
  linear_combination I*u*x*e

include hp hp' hq hr in
private lemma source_branch (l m : ℝ) (c : Cutoffs) (k : ℕ)
    (u : ℂ) (hu : u^2=1) (D : Kernel r (Δ m)) :
    let A : Sample (Δ m) (ix l) p q r :=
      ⟨c.window l m,D,u,hu,extNorm r,extNorm p,extNorm q⟩
    8*((p:ℂ)*q*r)^2*A.forcing k =
      (∫ x in -c.b..-c.a, sourceKernel (l+m) r k (-I*u) x)/((r:ℂ)*p*q) := by
  intro A
  unfold Sample.forcing Window.avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_div]
  change (∫ x in c.a..c.b, _) = _
  conv_lhs => rw [← neg_neg c.a, ← neg_neg c.b, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have xp : 0 < x := lt_of_lt_of_le (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)) hx.1
  have pa := ofReal_ne_zero.mpr hp'
  have qa := ofReal_ne_zero.mpr hq
  have ra := ofReal_ne_zero.mpr hr
  simp only [rhs,A,Sample.sourceMono,Sample.U,Sample.E,Sample.F,light,plane,Cutoffs.window,
    sourceKernel,InIn.M,extNorm]
  rw [← powers l m x xp,← planes hp x u,ofReal_neg,
    show -I * (-I*u) = -u by rw [← mul_assoc,neg_mul_neg,← sq,I_sq];ring]
  field_simp
  ring

include hp hp' hq hr in
/-- At zero tilt and finite endpoints these are precisely the source terms
obtained by applying the adjoint equation to the two ordered convolutions. -/
theorem forcing_eq (l m : ℝ) (L : Kernel r (Δ m)) (c : Cutoffs) (k : ℕ) :
    extract l p q L c (fun A => A.forcing k) =
      sourceCut (l+m) p q r k (-c.b) (-c.a) 0 := by
  have e := source_branch hp hp' hq hr l m c k 1 (by norm_num)
    (backward (c.window l m) L (phaseSource l r (-1) (by norm_num)))
  have f := source_branch hp hp' hq hr l m c k (-1) (by norm_num)
    (forward (c.window l m) L (phaseSource l r 1 (by norm_num)))
  simp only [neg_mul_neg,mul_one] at e f
  change 8*((p:ℂ)*q*r)^2*((minus l p q L c).forcing k-(plus l p q L c).forcing k) = _
  rw [mul_sub]
  unfold minus plus sourceCut
  rw [e,f]
  simp only [tilt,ofReal_zero,zero_add,sub_div]

private lemma split_source (w : ℝ) (r z : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    sourceKernel w r k z x =
      (-I*z)^k * (InIn.M (s w+k) z x + r*z * InIn.M (s w+k+1) z x) := by
  rw [succM _ _ _ hx]
  simp only [sourceKernel,InIn.M,show s w+k-1=s w-1+k by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),cpow_natCast,mul_pow]
  ring

private lemma source_eval (w : ℝ) (r : ℂ) (k : ℕ) (hk : 2 ≤ k)
    (j : ℂ) (hj : j.re = 0) (hi : j.im ≠ 0) :
    Evaluates (fun e a => ∫ x in a..a⁻¹, sourceKernel w r k (tilt j e) x)
      (j^(-s w)*(-I)^k * Gamma (s w+k) * (1+r*(s w+k))) := by
  refine ⟨fun e => (tilt j e)^(-s w)*(-I)^k * Gamma (s w+k) * (1+r*(s w+k)),?_,?_⟩
  · intro e he
    let z := tilt j e
    have hz : 0 < z.re := by simp [z,tilt,hj,he]
    have h : 0 < (s w+k).re := by
      have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
      norm_num [s,ix];linarith
    have h' : 0 < (s w+k+1).re := by rw [add_re,one_re];linarith
    have im (y : ℂ) (a : ℝ) (ha : 0 < a) (hb : a < 1) :
        IntervalIntegrable (InIn.M y z) volume a a⁻¹ :=
      ((Mcont y z).mono (fun _ hx => pos ha hb hx)).intervalIntegrable
    have t := ((time_limit h hz tendsto_id tendsto_inv_nhdsGT_zero).add
      ((time_limit h' hz tendsto_id tendsto_inv_nhdsGT_zero).const_mul (r*z))).const_mul ((-I*z)^k)
    have hn : z ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hz.ne')
    rw [Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using h.ne')),
      show -(s w+k+1) = -(s w+k)-1 by ring,cpow_sub _ _ hn,cpow_one,
      show -(s w+k) = -s w-k by ring,cpow_sub _ _ hn,cpow_natCast] at t
    have v : (-I*z)^k * (z^(-s w)/z^k*Gamma (s w+k)+
        r*z*(z^(-s w)/z^k/z*((s w+k)*Gamma (s w+k)))) =
        z^(-s w)*(-I)^k * Gamma (s w+k) * (1+r*(s w+k)) := by
      rw [mul_pow]; field_simp
    rw [v] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha hb
    simp only [id_eq]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (im _ a ha hb) ((im _ a ha hb).const_mul _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (split_source w r z k (pos ha hb hx)).symm
  · have h : ContinuousAt (fun z : ℂ => z^(-s w)*(-I)^k * Gamma (s w+k) * (1+r*(s w+k))) j :=
      (((continuousAt_id.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inr hi))).mul
        continuousAt_const).mul continuousAt_const).mul continuousAt_const
    apply h.tendsto.comp
    simpa using! ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

/-- All orders at once. The right hand side has no mixed propagator. -/
theorem forcing_abel (w : ℝ) (p q r : ℂ) (k : ℕ) (hk : 2 ≤ k) :
    Evaluates (sourceTime w p q r k) (sourceValue w p q r k) := by
  have t := ((source_eval w r k hk (-I) (by simp) (by simp)).add
    ((source_eval w r k hk I (by simp) (by simp)).scale (-1))).map
      (fun x => x/(r*p*q)) (by fun_prop)
  simp only [neg_one_mul,← sub_eq_add_neg,(Iphase w).1,(Iphase w).2] at t
  convert t using 1
  · rfl
  unfold sourceValue Complex.sinh
  ring

end Clock.Bulk.SK
