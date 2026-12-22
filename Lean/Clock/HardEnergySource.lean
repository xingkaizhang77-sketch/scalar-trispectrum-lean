module
public import Clock.HardTailODE
public import Clock.HardTailDamping
public import Clock.Reading

/-! The contact source in the external-energy equation. The two
frequencies sum to a, their original external normalizations stay fixed.
The product of the varied frequencies cancels before integration. -/
open Complex MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private def poly (A z : ℂ) := 1+z+A*z^2

private lemma powers (l m x : ℝ) (hx : 0 < x) :
    (-1/((↑(-x:ℝ)):ℂ))^4 * power (ix l) (-x) * power (Δ m) (-x) =
      (x:ℂ)^(s (l+m)-1) := by
  have hn := ofReal_ne_zero.mpr hx.ne'
  rw [show s (l+m)-1=ix l+Δ m-↑(4:ℕ) by unfold s Δ ix; push_cast; ring,
    cpow_sub _ _ hn,cpow_add _ _ hn,cpow_natCast,power,power,neg_neg,ofReal_neg]
  field_simp

private lemma planes (x a q r : ℝ) (u : ℂ) :
    exp (-I*r*u*(-(x:ℂ))) * exp (-I*↑(a-q:ℝ)*u*(-(x:ℂ))) * exp (-I*q*u*(-(x:ℂ))) =
      exp (-((-I*u*↑(a+r:ℝ))*x)) := by
  rw [← exp_add,← exp_add]
  congr 1
  push_cast
  ring

private lemma cancel (a q r b u x : ℂ) (e : b=a+r) (n : b ≠ 0) :
    (1+I*r*(u*(-x)))*(1+I*(a-q)*(u*(-x)))*(1+I*q*(u*(-x)))+
      (a-q)*q*(u*(-x))^2*(1+I*r*(u*(-x))) =
    poly (a*r/b^2) (-I*u*b*x) := by
  have v : (1+I*(a-q)*(u*(-x)))*(1+I*q*(u*(-x))) + (a-q)*q*(u*(-x))^2 =
      1 + I*a*(u*(-x)) := by
    ring_nf
    rw [I_sq]
    ring
  rw [mul_assoc (1+I*r*(u*(-x))),mul_comm _ (1+I*r*(u*(-x))),← mul_add,v]
  unfold poly
  field_simp
  rw [e]
  ring

private lemma energy_branch (l p q r m a : ℝ) (c : Cutoffs)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hb : 0 < a+r)
    (u : ℂ) (hu : u^2=1) (D : Kernel r (Δ m)) :
    let A : Sample (Δ m) (ix l) p q r :=
      ⟨c.window l m,D,u,hu,extNorm r,extNorm p,extNorm q⟩
    let B := A.atSum a
    8*((p:ℂ)*q*r)^2*(B.Q+↑(a-q:ℝ)*q*B.forcing 2) =
      (∫ x in -c.b..-c.a, InIn.vertex (l+m) (poly (a*r/(↑(a+r:ℝ):ℂ)^2))
        (-I*u*↑(a+r:ℝ)) x)/((r:ℂ)*p*q) := by
  intro A B
  have i := B.w.int ((B.U.cf.mul B.V.cf).mul B.W.cf)
  have j := B.w.int (f := B.sourceMono 2)
    (((((continuousOn_const.mul continuous_ofReal.continuousOn).pow 2).mul B.ce).mul B.cf).mul B.U.cf)
  unfold Sample.Q Sample.forcing Window.avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add i (j.const_mul _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_div]
  change (∫ x in c.a..c.b, _) = _
  conv_lhs => rw [← neg_neg c.a, ← neg_neg c.b, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have xp : 0 < x := (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)).trans_le hx.1
  have pa := ofReal_ne_zero.mpr hp.ne'
  have qa := ofReal_ne_zero.mpr hq.ne'
  have ra := ofReal_ne_zero.mpr hr.ne'
  simp only [rhs,B,A,Sample.atSum,Sample.sourceMono,Sample.U,Sample.V,Sample.W,
    Sample.E,Sample.F,light,plane,Cutoffs.window,Pi.mul_apply,InIn.vertex,InIn.M,extNorm]
  rw [← powers l m x xp,← planes x a q r u,ofReal_neg,ofReal_sub,
    ← cancel a q r (↑(a+r:ℝ):ℂ) u x (ofReal_add a r) (ofReal_ne_zero.mpr hb.ne')]
  field_simp
  ring

private def pair (w b : ℝ) (A d : ℂ) (c : Cutoffs) :=
  ((∫ x in -c.b..-c.a, InIn.vertex w (poly A) (-I*b) x) -
    (∫ x in -c.b..-c.a, InIn.vertex w (poly A) (I*b) x))/d

private lemma pair_eq (w b : ℝ) (A d : ℂ) :
    Regular (pair w b A d) ∧ ∀ ε a : ℝ, 0 < a → a < 1 →
      observation (pair w b A d) ε a =
        (dressed w (poly A) (-I*b) ε a - dressed w (poly A) (I*b) ε a)/d := by
  let V := InIn.vertex w (poly A)
  let f := fun x => (V (-I*b) x - V (I*b) x)/d
  have cv (z : ℂ) : ContinuousOn (V z) (Ioi 0) :=
    (Mcont _ _).mul (show Continuous (fun x : ℝ => poly A (z*x)) by unfold poly;fun_prop).continuousOn
  have cf : ContinuousOn f (Ioi 0) := ((cv _).sub (cv _)).div_const _
  have e : pair w b A d = (fun c => ∫ x in -c.b..-c.a, f x) := by
    unfold pair
    ext c : 1
    have i (z : ℂ) : IntervalIntegrable (V z) volume (-c.b) (-c.a) :=
      ((cv z).mono (fun _ hx => (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)).trans_le hx.1 :
        uIcc (-c.b) (-c.a) ⊆ Ioi 0)).intervalIntegrable
    unfold f
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (i _) (i _)]
  rw [e]
  constructor
  · intro ε a _ ha hs
    have c : ContinuousOn (sampleAt (fun c => ∫ x in -c.b..-c.a, f x) a) (uIcc a a⁻¹) := by
      have v := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        ((cf.mono (fun _ hx => pos ha hs hx : uIcc a a⁻¹ ⊆ Ioi 0)).intervalIntegrable) left_mem_uIcc
      apply v.congr
      intro t ht
      rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩]
      simp only [neg_neg]
    exact ((show Continuous (weightAt ε) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable
  intro ε a ha hs
  trans average ε a (fun t => ∫ x in a..t, f x)
  · apply average_ext ε a ha hs
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩]
    simp only [neg_neg]
  rw [average_integral _ _ _ ha hs cf]
  have i (z : ℂ) : IntervalIntegrable (fun x => damping ε x * V z x) volume a a⁻¹ :=
    ((show Continuous (damping ε) by unfold damping;fun_prop).continuousOn.mul
      ((cv z).mono fun _ hx => pos ha hs hx)).intervalIntegrable
  simp only [f,dressed,add_sub_add_right_eq_sub,← mul_div_assoc,mul_sub,
    intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (i _) (i _)]

private lemma energy_eq (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (a : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : r ≤ a) :
    (fun c => extract l p q L c (fun A => (A.atSum a).Q +
      (↑(a-q:ℝ):ℂ)*q*(A.atSum a).forcing 2)) =
      pair (l+m) (a+r) (a*r/(↑(a+r:ℝ):ℂ)^2) ((r:ℂ)*p*q) := by
  have hb : 0 < a+r := by linarith
  unfold pair
  ext c : 1
  have e := energy_branch l p q r m a c hp hq hr hb 1 (by norm_num)
    (backward (c.window l m) L (phaseSource l r (-1) (by norm_num)))
  have f := energy_branch l p q r m a c hp hq hr hb (-1) (by norm_num)
    (forward (c.window l m) L (phaseSource l r 1 (by norm_num)))
  simp only [neg_mul_neg,mul_one] at e f
  let S := fun A : Sample (Δ m) (ix l) p q r =>
    (A.atSum a).Q+(↑(a-q:ℝ):ℂ)*q*(A.atSum a).forcing 2
  change 8*((p:ℂ)*q*r)^2*(S (minus l p q L c)-S (plus l p q L c)) = _
  rw [mul_sub]
  unfold S minus plus
  rw [e,f,sub_div]

section Joint

/- The ordered limits can be taken locally uniformly by allowing the
energy to vary jointly with the regulator. The real decay rate stays
fixed at ε in the first limit. -/
variable {ι : Type} {l : Filter ι} {a : ι → ℝ} {z : ι → ℂ} {Z : ℂ}

private lemma small_joint (w : ℝ) (ha : Tendsto a l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 Z)) :
    Tendsto (fun i => boundary w (z i) (a i) - (a i:ℂ)^s w) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun u : ℝ => u^((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)).tendsto
  have h := (ht.comp ha).mul ((hz.norm.pow 2).const_mul 3)
  rw [zero_mul] at h
  have hn : Tendsto (fun i => ‖z i*(a i:ℂ)‖) l (𝓝 0) := by
    simpa using (hz.mul (ha.mono_right nhdsWithin_le_nhds).ofReal).norm
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [ha.eventually self_mem_nhdsWithin,hn.eventually (gt_mem_nhds one_pos)] with i hi hv
  have hp := mem_Ioi.mp hi
  unfold boundary
  rw [← mul_one ((a i:ℂ)^s w),mul_assoc,one_mul,← mul_sub,norm_mul,norm_cpow_eq_rpow_re_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (Taylor _ (le_of_lt hv)) (Real.rpow_nonneg hp.le _)).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow,← mul_assoc 3,
    mul_left_comm,← Real.rpow_natCast (n := 2) (x := a i),← Real.rpow_add hp]
  norm_num [s,ix,mul_comm,Function.comp_apply]

private lemma big_joint (w : ℝ) (ha : Tendsto a l atTop) (hz : Tendsto z l (𝓝 Z))
    (hZ : 0 < Z.re) (he : ∀ i, (z i).re = Z.re) :
    Tendsto (fun i => boundary w (z i) (a i)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s w).re _ hZ).comp ha).add
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s w).re+1) _ hZ).comp ha).mul hz.norm)
  rw [zero_mul,add_zero] at h
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
  unfold boundary
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (norm_nonneg _)) (norm_nonneg _)).trans
  simp only [Function.comp_apply]
  rw [norm_cpow_eq_rpow_re_of_pos hi,Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,
    norm_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hi,Real.rpow_add hi,Real.rpow_one,he]
  simp only [mul_zero,sub_zero,neg_mul]
  exact le_of_eq (by ring)

variable [l.IsCountablyGenerated]

private lemma time_joint {y : ℂ} (hy : 0 < y.re) (ha : Tendsto a l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 Z)) (hZ : 0 < Z.re) (he : ∀ i, (z i).re = Z.re) :
    Tendsto (fun i => ∫ t in a i..(a i)⁻¹, InIn.M y (z i) t) l (𝓝 (Z^(-y)*Gamma y)) := by
  let f := fun i => (Ioc (a i) (a i)⁻¹).indicator (InIn.M y (z i))
  let μ := volume.restrict (Ioi (0:ℝ))
  have c : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ :=
    .of_forall fun i => ((Mcont _ _).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioc
  have b : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖f i t‖ ≤ ‖InIn.M y Z t‖ := by
    apply Eventually.of_forall
    intro i
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc (a i) (a i)⁻¹
    · simp [f,ht,InIn.M,Complex.norm_exp,he]
    · simp [f,ht]
  have g : ∀ᵐ t ∂μ, Tendsto (fun i => f i t) l (𝓝 (InIn.M y Z t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have u := ((hz.mul_const (t:ℂ)).neg.cexp).const_mul ((t:ℂ)^(y-1))
    apply u.congr'
    filter_upwards [(ha.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (mem_Ioi.mp ht)),
      (tendsto_inv_nhdsGT_zero.comp ha).eventually (eventually_ge_atTop t)] with i hi hj
    exact (indicator_of_mem (show t ∈ Ioc (a i) (a i)⁻¹ from ⟨hi,hj⟩) (InIn.M y (z i))).symm
  rw [← laplace hy hZ]
  apply (tendsto_integral_filter_of_dominated_convergence _ c b (Mint hy hZ).norm g).congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (ha.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)] with i hi hj
  have p := mem_Ioi.mp hi
  unfold μ f
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (a i) (a i)⁻¹ ⊆ Ioi 0 from fun _ hx => p.trans hx.1),
    intervalIntegral.integral_of_le (hj.trans ((one_lt_inv₀ p).mpr hj)).le]

private lemma fp_joint (w : ℝ) {P : ι → ℂ → ℂ} {u v : ι → ℂ} {U V : ℂ}
    (hp : ∀ i t, P i t = 1+t+u i*t^2+v i*t^3)
    (ha : Tendsto a l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V))
    (hz : Tendsto z l (𝓝 Z)) (hZ : 0 < Z.re) (he : ∀ i, (z i).re = Z.re) :
    Tendsto (fun i => fp w (P i) (z i) (a i) (a i)⁻¹) l (𝓝 (value w U V Z)) := by
  have h : 0 < (s w+2).re := by norm_num [s,ix]
  have hn := ne_of_apply_ne Complex.re (by simpa using hZ.ne' : Z.re ≠ (0:ℂ).re)
  have m := time_joint h ha hz hZ he
  have n := time_joint (y := s w+2+1) (by rw [add_re,one_re];linarith) ha hz hZ he
  have g := (((big_joint w (tendsto_inv_nhdsGT_zero.comp ha) hz hZ he).sub
    (small_joint w ha hz)).add ((hz.pow 2).mul m)).div_const (s w)
  have t := (g.add ((hu.mul (hz.pow 2)).mul m)).add ((hv.mul (hz.pow 3)).mul n)
  have x : Z^(-(s w+2)) = Z^(-s w)/Z^2 := by rw [neg_add,← sub_eq_add_neg,cpow_sub _ _ hn,cpow_ofNat]
  have y : Z^(-(s w+2+1)) = Z^(-s w)/Z^3 := by
    rw [show -(s w+2+1) = -s w-3 by ring,cpow_sub _ _ hn,cpow_ofNat]
  rw [x,y,Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using h.ne'))] at t
  convert t.congr' (f₂ := fun i => fp w (P i) (z i) (a i) (a i)⁻¹) ?_ using 2
  · unfold value
    field_simp
    ring
  · filter_upwards [ha.eventually self_mem_nhdsWithin,
      (ha.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)] with i hi hj
    exact (split_fp w (P i) _ _ _ (hp i) hi (hj.trans ((one_lt_inv₀ hi).mpr hj)).le).symm

private def quadCoeff (A j : ℂ) (e : ℝ) := (A*j^2+e*j)/(tilt j e)^2
private def cubicCoeff (A j : ℂ) (e : ℝ) := e*A*j^2/(tilt j e)^3
private def tilted (A j : ℂ) (e : ℝ) (t : ℂ) :=
  1+t+quadCoeff A j e*t^2+cubicCoeff A j e*t^3
private def evaluated (w : ℝ) (A j : ℂ) (e : ℝ) :=
  value w (quadCoeff A j e) (cubicCoeff A j e) (tilt j e)

private lemma dressed_fp (w : ℝ) (A j : ℂ) {e : ℝ} (he : 0 < e) (hj : j.re = 0) (a : ℝ) :
    dressed w (poly A) j e a = fp w (tilted A j e) (tilt j e) a a⁻¹ := by
  have n : tilt j e ≠ 0 := ne_of_apply_ne re (by simp [tilt,hj,he.ne'])
  unfold dressed fp
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have k : exp (-(tilt j e*t)) = exp (-(e:ℂ)*t)*exp (-(j*t)) := by
    rw [← exp_add]; congr 1; unfold tilt; ring
  simp only [damping,InIn.vertex,InIn.M,poly,tilted,quadCoeff,cubicCoeff,k]
  field_simp
  unfold tilt
  ring

omit [l.IsCountablyGenerated] in
private lemma coeffs {u j : ι → ℂ} {U J : ℂ} {e : ι → ℝ} {E : ℝ}
    (hu : Tendsto u l (𝓝 U)) (hj : Tendsto j l (𝓝 J)) (he : Tendsto e l (𝓝 E))
    (h : tilt J E ≠ 0) :
    Tendsto (fun i => quadCoeff (u i) (j i) (e i)) l (𝓝 (quadCoeff U J E)) ∧
    Tendsto (fun i => cubicCoeff (u i) (j i) (e i)) l (𝓝 (cubicCoeff U J E)) := by
  have hz := he.ofReal.add hj
  exact ⟨((hu.mul (hj.pow 2)).add (he.ofReal.mul hj)).div (hz.pow 2) (pow_ne_zero _ h),
    ((he.ofReal.mul hu).mul (hj.pow 2)).div (hz.pow 3) (pow_ne_zero _ h)⟩

private lemma dressed_joint (w : ℝ) {u j : ι → ℂ} {U J : ℂ} {e : ℝ} (he : 0 < e)
    (ha : Tendsto a l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 U)) (hj : Tendsto j l (𝓝 J))
    (hJ : J.re = 0) (h : ∀ i, (j i).re = 0) :
    Tendsto (fun i => dressed w (poly (u i)) (j i) e (a i)) l (𝓝 (evaluated w U J e)) := by
  have hZ : 0 < (tilt J e).re := by simp [tilt,hJ,he]
  have n : tilt J e ≠ 0 := ne_of_apply_ne re (by simpa using hZ.ne')
  obtain ⟨p,q⟩ := coeffs hu hj (tendsto_const_nhds (x := e)) n
  have v := fp_joint w (P := fun i => tilted (u i) (j i) e) (fun _ _ => rfl)
    ha p q (hj.const_add (e:ℂ)) hZ (fun i => by simp [h,hJ])
  exact v.congr fun i => (dressed_fp w _ _ he (h i) _).symm

private def Aenergy (r x : ℝ) := (x:ℂ)*r/(↑(x+r:ℝ):ℂ)^2
private def freqAt (r : ℝ) (σ : ℂ) (x : ℝ) := σ*(↑(x+r:ℝ):ℂ)
private def limitAt (w r : ℝ) (d : ℂ) (e x : ℝ) :=
  (evaluated w (Aenergy r x) (freqAt r (-I) x) e -
   evaluated w (Aenergy r x) (freqAt r I x) e)/d

omit [l.IsCountablyGenerated] in
private lemma A_joint {x : ι → ℝ} {X r : ℝ} (hx : Tendsto x l (𝓝 X)) (hr : 0 < X+r) :
    Tendsto (fun i => Aenergy r (x i)) l (𝓝 (Aenergy r X)) :=
  (hx.ofReal.mul_const (r:ℂ)).div ((hx.add_const r).ofReal.pow 2)
    (pow_ne_zero 2 (ofReal_ne_zero.mpr hr.ne'))

omit [l.IsCountablyGenerated] in
private lemma limit_joint (w r : ℝ) (d : ℂ) {x e : ι → ℝ} {X E : ℝ}
    (hx : Tendsto x l (𝓝 X)) (he : Tendsto e l (𝓝 E)) (hr : 0 < X+r) :
    Tendsto (fun i => limitAt w r d (e i) (x i)) l (𝓝 (limitAt w r d E X)) := by
  have v (σ : ℂ) (hs : σ.im ≠ 0) :
      Tendsto (fun i => evaluated w (Aenergy r (x i)) (freqAt r σ (x i)) (e i)) l
        (𝓝 (evaluated w (Aenergy r X) (freqAt r σ X) E)) := by
    have hJ : (tilt (freqAt r σ X) E).im ≠ 0 := by simp [tilt,freqAt,hs,hr.ne']
    have n := ne_of_apply_ne im (by simpa using hJ : (tilt (freqAt r σ X) E).im ≠ (0:ℂ).im)
    have hj := (hx.add_const r).ofReal.const_mul σ
    obtain ⟨u,v⟩ := coeffs (A_joint hx hr) hj he n
    exact (((he.ofReal.add hj).cpow tendsto_const_nhds (mem_slitPlane_iff.mpr (.inr hJ))).mul_const
      (Gamma (s w+2))).mul ((u.const_add (1/s w)).add (v.mul_const (s w+2)))
  exact ((v (-I) (by simp)).sub (v I (by simp))).div_const d

private lemma dressed_pair (w r : ℝ) (d : ℂ) {e : ℝ} (he : 0 < e)
    {x : ι → ℝ} {X : ℝ} (hx : Tendsto x l (𝓝 X)) (hr : 0 < X+r)
    (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun i =>
      (dressed w (poly (Aenergy r (x i))) (freqAt r (-I) (x i)) e (a i) -
        dressed w (poly (Aenergy r (x i))) (freqAt r I (x i)) e (a i))/d)
      l (𝓝 (limitAt w r d e X)) := by
  have h (σ : ℂ) (hs : σ.re = 0) := dressed_joint w he ha (A_joint hx hr)
    ((hx.add_const r).ofReal.const_mul σ) (by simp [hs]) (fun i => by simp [hs])
  exact ((h (-I) (by simp)).sub (h I (by simp))).div_const d

end Joint

private lemma limit_zero (w r x : ℝ) (d : ℂ) (hx : 0 < x+r) :
    limitAt w r d 0 x = 2*Complex.sinh (angle w)*Gamma (s w+2)/d*
      (↑(x+r:ℝ):ℂ)^(-s w)*(1/s w+(x:ℂ)*r/(↑(x+r:ℝ):ℂ)^2) := by
  have v (j : ℂ) (hj : j ≠ 0) :
      evaluated w (Aenergy r x) j 0 = value w (Aenergy r x) 0 j := by
    simp [evaluated,quadCoeff,cubicCoeff,tilt,hj]
  have pow (z : ℂ) : (z*↑(x+r:ℝ))^(-s w) = z^(-s w)*(↑(x+r:ℝ):ℂ)^(-s w) :=
    mul_cpow (by rw [arg_ofReal_of_nonneg hx.le,add_zero]; exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩) _
  unfold limitAt freqAt
  have n := ofReal_ne_zero.mpr hx.ne'
  rw [v _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) n), v _ (mul_ne_zero I_ne_zero n)]
  unfold value Complex.sinh Aenergy
  rw [pow,pow,(Iphase w).1,(Iphase w).2]
  ring

/-- The physical SK average of the contact source in the energy equation.
For a ≥ r the total frequency a+r is positive. The frequency a−q
can pass through zero, since its external normalization is fixed at p. -/
theorem read_energy_source (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (a : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : r ≤ a) :
    Reads (fun c => extract l p q L c (fun A => (A.atSum a).Q +
      (↑(a-q:ℝ):ℂ)*q*(A.atSum a).forcing 2))
      (2*Complex.sinh (angle (l+m))*Gamma (s (l+m)+2)/((r:ℂ)*p*q) *
        (↑(a+r:ℝ):ℂ)^(-s (l+m)) * (1/s (l+m) + (a:ℂ)*r/(↑(a+r:ℝ):ℂ)^2)) := by
  have hb : 0 < a+r := by linarith
  rw [energy_eq l p q L a hp hq hr ha,← limit_zero (l+m) r a _ hb]
  let d := (r:ℂ)*p*q
  have h := pair_eq (l+m) (a+r) (Aenergy r a) d
  refine ⟨h.1,fun e => limitAt (l+m) r d e a,?_,?_⟩
  · intro e he
    apply (dressed_pair (l+m) r d he (tendsto_const_nhds (x := a)) hb tendsto_id).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with t ht hs using (h.2 e t ht hs).symm
  · exact limit_joint (l+m) r d tendsto_const_nhds
      (tendsto_id.mono_right nhdsWithin_le_nhds) hb

/-- Both regulator limits are uniform in the external energy on the
whole interval from the folded point r to the physical energy p+q. -/
theorem uniform_energy_source (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m))
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ F : ℝ → Wave, (∀ e : ℝ, 0 < e →
      TendstoUniformlyOn (fun t x => observation (fun c => extract l p q L c (fun A =>
        (A.atSum x).Q + (↑(x-q:ℝ):ℂ)*q*(A.atSum x).forcing 2)) e t)
        (F e) (𝓝[>] 0) (Icc r (p+q))) ∧
    TendstoUniformlyOn F (fun x => 2*Complex.sinh (angle (l+m))*Gamma (s (l+m)+2)/
      ((r:ℂ)*p*q) * (↑(x+r:ℝ):ℂ)^(-s (l+m)) *
      (1/s (l+m) + (x:ℂ)*r/(↑(x+r:ℝ):ℂ)^2)) (𝓝[>] 0) (Icc r (p+q)) := by
  let d := (r:ℂ)*p*q
  let J := Icc r (p+q)
  let f := fun x => (𝓝[>] (0:ℝ)) ×ˢ (𝓝[J] x)
  have hx (x : ℝ) : Tendsto Prod.snd (f x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht (x : ℝ) : Tendsto Prod.fst (f x) (𝓝[>] 0) := tendsto_fst
  have hJ (x : ℝ) : ∀ᶠ y in f x, y.2 ∈ J := tendsto_snd.eventually self_mem_nhdsWithin
  have posx (x : ℝ) (h : x ∈ J) := add_pos (hr.trans_le h.1) hr
  refine ⟨limitAt (l+m) r d,?_,?_⟩
  · intro e he
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x h
    have v := limit_joint (l+m) r d (hx x) (tendsto_const_nhds (x := e)) (posx x h)
    have z := dressed_pair (l+m) r d he (hx x) (posx x h) (ht x)
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    have c := v.dist z
    rw [dist_self] at c
    apply c.congr'
    filter_upwards [hJ x,(ht x).eventually self_mem_nhdsWithin,
      ((ht x).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)] with y hy h₁ h₂
    rw [energy_eq l p q L y.2 hp hq hr hy.1,(pair_eq _ _ _ _).2 e y.1 h₁ h₂]
    rfl
  · rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x h
    have v := limit_joint (l+m) r d (hx x) (tendsto_const_nhds (x := 0)) (posx x h)
    have z := limit_joint (l+m) r d (hx x) ((ht x).mono_right nhdsWithin_le_nhds) (posx x h)
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    have c := v.dist z
    rw [dist_self] at c
    apply c.congr'
    filter_upwards [hJ x] with y hy
    rw [limit_zero _ _ _ _ (posx _ hy)]

end Clock.Bulk.SK
