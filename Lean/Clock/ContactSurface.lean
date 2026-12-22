module
public import Clock.Reading

/-! Boundary terms of contact vertices. At the future end the two
light products agree through first order. At the past end the same
Abel averaging as in the contact integral kills every polynomial
times a plane wave of nonzero total frequency. -/
open Complex MeasureTheory Filter Set Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private lemma sub_zero_read {f g : Cutoffs → ℂ} (hf : Reads f 0) (hg : Reads g 0) :
    Reads (fun c => f c - g c) 0 := by
  simpa only [mul_zero,add_zero,Pi.add_def,Pi.smul_def,smul_eq_mul,neg_one_mul,← sub_eq_add_neg]
    using hf.add (hg.scale (-1))

private lemma future_read (f : Wave) (hf : Tendsto f future (𝓝 0)) :
    Reads (fun c => f c.b) 0 := by
  have e {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
      sampleAt (fun c => f c.b) a x = f (-a) := by
    rw [sampleAt,dite_eq_left ⟨ha,hx⟩]
  constructor
  · intro ε a _ ha hs
    have c : ContinuousOn (sampleAt (fun c => f c.b) a) (uIcc a a⁻¹) :=
      continuousOn_const.congr (fun x hx => e ha (pos ha hs hx))
    exact ((show Continuous (weightAt ε) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable
  refine ⟨fun _ => 0,?_,tendsto_const_nhds⟩
  intro ε _
  have n : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).neg
    filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
  have d : Continuous (damping ε) := by unfold damping;fun_prop
  have h := ((d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul (hf.comp n)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  rw [observation,average_ext ε a ha hs (G := fun _ => f (-a)) (fun _ hx => e ha hx)]
  have i := (show Continuous (weightAt ε) by unfold weightAt;fun_prop).intervalIntegrable a a⁻¹ (μ := volume)
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := damping ε) (f' := fun t => -weightAt ε t)
    (fun t _ => damping_deriv ε t) i.neg
  rw [intervalIntegral.integral_neg] at z
  simp only [InIn.average,intervalIntegral.integral_mul_const,Function.comp_apply]
  linear_combination f (-a)*z

private def endTerm (y j : ℂ) : Wave := fun t => (t:ℂ)^y * exp (-(j*t))

private lemma endTerm_decay (y j : ℂ) (hj : j.re = 0) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun t => damping ε t * endTerm y j t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero y.re _ he).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (y.re+1) _ he).mul_const ε)
  rw [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [damping,endTerm,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,
    neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,hj,zero_mul,neg_zero,
    Real.exp_zero,mul_one,Real.rpow_add hx,Real.rpow_one]
  rw [← ofReal_mul,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  ring

private lemma past_read (y j : ℂ) (hy : 0 < (y+2).re) (hj : j.re = 0) (hi : j.im ≠ 0) :
    Reads (fun c => endTerm y j (-c.a)) 0 := by
  have c : ContinuousOn (endTerm y j) (Ioi 0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl ht))).mul (by fun_prop)
  have e {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
      sampleAt (fun u => endTerm y j (-u.a)) a x = endTerm y j x := by
    rw [sampleAt,dite_eq_left ⟨ha,hx⟩];simp
  constructor
  · intro ε a _ ha hs
    have v : ContinuousOn (sampleAt (fun u => endTerm y j (-u.a)) a) (uIcc a a⁻¹) :=
      (c.mono (fun _ hx => pos ha hs hx)).congr (fun x hx => e ha (pos ha hs hx))
    exact ((show Continuous (weightAt ε) by unfold weightAt;fun_prop).continuousOn.mul v).intervalIntegrable
  have v : Tendsto (fun ε : ℝ => (ε:ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow 2)
  have t := (abelTerm_eval hy hj hi).scalar v
  rw [zero_mul] at t
  obtain ⟨F,hF,h⟩ := t
  refine ⟨F,?_,h⟩
  intro ε he
  have w := ((endTerm_decay y j hj he).comp tendsto_inv_nhdsGT_zero).add (hF ε he)
  rw [zero_add] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  rw [observation,average_ext ε a ha hs (G := endTerm y j) (fun _ hx => e ha hx)]
  simp only [Function.comp_apply,InIn.average,abelTerm,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [InIn.M]
  rw [show y+2-1=y+1 by ring,cpow_add _ _ (ofReal_ne_zero.mpr (pos ha hs hx).ne'),cpow_one]
  simp only [endTerm,weightAt,tilt,show -(((ε:ℂ)+j)*x) = -(ε:ℂ)*x + -(j*x) by ring,exp_add]
  ring

/-- Multiplication by a polynomial in conformal time preserves the
vanishing of every nonnegative moment at the past endpoint. -/
private def Past (g : Wave) := ∀ n : ℕ, Reads (fun c => g c.a*(c.a:ℂ)^n) 0
private def Poly (f : Wave) := ∀ g, Past g → Past (g*f)

private lemma poly_const (z : ℂ) : Poly (fun _ => z) := by
  intro g h n
  have e := (h n).scale z
  rw [mul_zero] at e
  convert e using 1
  ext c : 1
  simp [mul_comm,mul_assoc]

private lemma poly_id : Poly (fun x : ℝ => (x:ℂ)) := by
  intro g h n
  convert h (n+1) using 1
  ext c : 1
  simp [pow_succ,mul_assoc,mul_comm]

private lemma Poly.mul {f h : Wave} (p : Poly f) (q : Poly h) :
    Poly (fun x => f x*h x) := by
  intro g hg
  simpa only [mul_assoc,Pi.mul_def] using q _ (p _ hg)

private lemma Poly.add {f h : Wave} (p : Poly f) (q : Poly h) :
    Poly (fun x => f x+h x) := by
  intro g hg n
  have e := (p _ hg n).add (q _ hg n)
  simpa only [add_zero,Pi.add_def,Pi.mul_apply,mul_add,add_mul] using e

private def PlanePoly (k : ℝ) (σ : ℂ) (f : Wave) :=
  ∃ P : Wave, Poly P ∧ ∀ x : ℝ, f x = exp (-I*k*σ*x)*P x

private lemma PlanePoly.prod {p q : ℝ} {σ : ℂ} {f g : Wave}
    (h : PlanePoly p σ f) (k : PlanePoly q σ g) : PlanePoly (p+q) σ (f*g) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨Q,hq,eq⟩ := k
  refine ⟨_,hp.mul hq,fun x => ?_⟩
  rw [Pi.mul_apply,ep,eq,ofReal_add,
    show -I*((p:ℂ)+q)*σ*x = -I*p*σ*x+ -I*q*σ*x by ring,exp_add]
  ring

private lemma PlanePoly.add {p : ℝ} {σ : ℂ} {f g : Wave}
    (h : PlanePoly p σ f) (k : PlanePoly p σ g) : PlanePoly p σ (fun x => f x+g x) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨Q,hq,eq⟩ := k
  exact ⟨_,hp.add hq,fun x => by simp only [ep,eq,mul_add]⟩

private lemma PlanePoly.vel {p : ℝ} {σ : ℂ} {v : Wave}
    (h : PlanePoly p σ v) : PlanePoly p σ (Bulk.vel v) := by
  obtain ⟨P,hp,ep⟩ := h
  refine ⟨_,((poly_const (-1)).mul poly_id).mul hp,fun x => ?_⟩
  rw [Bulk.vel,ep]
  ring

private structure ProductData (p : ℝ) (σ : ℂ) (f v : Wave) (N : ℂ) : Prop where
  jet : Jet f v N
  field : PlanePoly p σ f
  slope : PlanePoly p σ v

private lemma light_data (p : ℝ) (σ : ℂ) (hσ : σ^2 = 1) :
    ProductData p σ (external p σ hσ).f (external p σ hσ).v (extNorm p) := by
  refine ⟨light_jet p σ _ hσ,?_,?_⟩
  · refine ⟨_,((poly_const 1).add ((poly_const (I*p)).mul ((poly_const σ).mul poly_id))).mul
      (poly_const (extNorm p)),fun x => ?_⟩
    simp only [external,light,plane]
    ring
  · refine ⟨_,((poly_const ((p:ℂ)^2)).mul poly_id).mul (poly_const (extNorm p)),fun x => ?_⟩
    simp only [external,light,plane]
    ring

private lemma ProductData.prod {p q : ℝ} {σ N M : ℂ} {f v g u : Wave}
    (h : ProductData p σ f v N) (k : ProductData q σ g u M) :
    ProductData (p+q) σ (f*g) (dprod f g v u) (N*M) :=
  ⟨h.jet.prod k.jet,h.field.prod k.field,(h.slope.prod k.field).add (h.field.prod k.slope)⟩

private def endpoint (l m : ℝ) (f : Wave) : Wave := fun t =>
  (-1/(t:ℂ))^3*power (Δ m) t*power (ix l) t*f t

private lemma past_zero (l m : ℝ) {k : ℝ} (hk : 0 < k) {f : Wave} {σ : ℂ} (hσ : σ^2=1)
    (h : PlanePoly k σ f) : Reads (fun c => endpoint l m f c.a) 0 := by
  let g : Wave := fun t => endpoint l m (fun x => exp (-I*k*σ*x)) t
  have p : Past g := by
    intro n
    have hj : (-I*k*σ).re = 0 ∧ (-I*k*σ).im ≠ 0 := by
      rcases sq_eq_one_iff.mp hσ with h|h <;> simp [h,hk.ne']
    have hy : 0 < (s (l+m)+n+2).re := by
      simp [s,ix]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have z := (past_read (s (l+m)+n) _ hy hj.1 hj.2).scale ((-1)^n)
    rw [mul_zero] at z
    convert z using 1
    ext c : 1
    have hn := ofReal_ne_zero.mpr (neg_pos.mpr c.ha).ne'
    have ha := ofReal_ne_zero.mpr c.ha.ne
    have e : s (l+m) = Δ m + ix l - ↑(3:ℕ) := by unfold s Δ ix; push_cast;ring
    simp only [Pi.smul_apply,smul_eq_mul,g,endpoint,power,endTerm,e,cpow_add _ _ hn,
      cpow_sub _ _ hn,cpow_natCast]
    simp only [ofReal_neg]
    rw [show (-(c.a:ℂ))^n = (-1:ℂ)^n*(c.a:ℂ)^n by rw [← mul_pow,neg_one_mul]]
    field_simp
    rw [← pow_mul,mul_comm n 2,pow_mul,neg_one_sq,one_pow,mul_one]
  obtain ⟨P,hp,e⟩ := h
  convert hp g p 0 using 1
  ext c : 1
  simp only [g,endpoint,e,Pi.mul_apply,pow_zero,mul_one,mul_assoc]

private lemma surf_zero (l m : ℝ) {k : ℝ} (hk : 0 < k) {f g : Wave}
    (p : PlanePoly k 1 f) (q : PlanePoly k (-1) g) (u : quad (f-g)) :
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 := by
  have j := sub_zero_read (past_zero l m hk (by norm_num) p) (past_zero l m hk (by norm_num) q)
  have b : bounded (power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp ht))]
    simp [ix]
  have k : Tendsto (fun t => endpoint l m f t - endpoint l m g t) future (𝓝 0) := by
    have d := ((b.times u).decay m).neg
    rw [neg_zero] at d
    apply d.congr'
    exact .of_forall fun t => by
      simp only [endpoint,Pi.sub_apply]
      ring
  convert sub_zero_read (future_read _ k) j using 1
  ext c : 1
  simp only [Window.surf,Window.edge,Cutoffs.window,endpoint]
  ring

private lemma closed_zero (l m : ℝ) {p : ℝ} {N : ℂ} {f g v u : Wave}
    (e : 0 < p) (a : ProductData p 1 f v N) (b : ProductData p (-1) g u N) :
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 ∧
    Reads (fun c => (c.window l m).surf (vel v) - (c.window l m).surf (vel u)) 0 ∧
    Reads (fun c => Bulk.surface (c.window l m) f v - Bulk.surface (c.window l m) g u) 0 := by
  have h : quad (f-g) := by
    apply (a.jet.value.sub b.jet.value).congr_left
    intro x
    simp
  have k : quad (vel v-vel u) := by
    apply (b.jet.slope.sub a.jet.slope).congr_left
    intro x
    simp only [Pi.sub_apply,vel,logDeriv]
    ring
  have i := surf_zero l m e a.field b.field h
  have j := surf_zero l m e a.slope.vel b.slope.vel k
  refine ⟨i,j,?_⟩
  have r := (j.add (i.scale (Δ m+ix l))).scale (1/2)
  simp only [mul_zero,add_zero] at r
  convert r using 1
  ext c : 1
  simp only [Bulk.surface,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Both contact endpoints for a pair of equal positive frequencies. -/
theorem pair_surfaces_of_pos (l m r : ℝ) (hr : 0 < r) :
    let U := external r 1 (by norm_num)
    let V := external r (-1) (by norm_num)
    let f := U.f*U.f
    let g := V.f*V.f
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 ∧
    Reads (fun c => (c.window l m).surf (vel (dp U U)) - (c.window l m).surf (vel (dp V V))) 0 ∧
    Reads (fun c => Bulk.surface (c.window l m) f (dp U U) -
      Bulk.surface (c.window l m) g (dp V V)) 0 := by
  have a := light_data r 1 (by norm_num)
  have b := light_data r (-1) (by norm_num)
  exact closed_zero l m (add_pos hr hr) (a.prod a) (b.prod b)

/-- The three contact boundary terms for two light legs. The total
frequency is one, and both legs have frequency 1/2. -/
theorem pair_surfaces (l m : ℝ) :
    let U := external (1/2) 1 (by norm_num)
    let V := external (1/2) (-1) (by norm_num)
    let f := U.f*U.f
    let g := V.f*V.f
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 ∧
    Reads (fun c => (c.window l m).surf (vel (dp U U)) - (c.window l m).surf (vel (dp V V))) 0 ∧
    Reads (fun c => Bulk.surface (c.window l m) f (dp U U) -
      Bulk.surface (c.window l m) g (dp V V)) 0 := by
  exact pair_surfaces_of_pos l m (1/2) (by norm_num)

/-- The surface terms in the cyclic three-leg reduction vanish under
the same averaging as the direct and the mixed hard interactions. -/
theorem triangle_surfaces_of_pos (l m p q r : ℝ) (h : 0 < p+q+r) :
    let U := external p 1 (by norm_num)
    let V := external q 1 (by norm_num)
    let W := external r 1 (by norm_num)
    let U' := external p (-1) (by norm_num)
    let V' := external q (-1) (by norm_num)
    let W' := external r (-1) (by norm_num)
    let f := U.f*V.f*W.f
    let g := U'.f*V'.f*W'.f
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 ∧
    Reads (fun c => (c.window l m).surf (vel (triD U V W)) -
      (c.window l m).surf (vel (triD U' V' W'))) 0 ∧
    Reads (fun c => Bulk.surface (c.window l m) f (triD U V W) -
      Bulk.surface (c.window l m) g (triD U' V' W')) 0 :=
  closed_zero l m h (((light_data p 1 (by norm_num)).prod (light_data q 1 (by norm_num))).prod
    (light_data r 1 (by norm_num))) (((light_data p (-1) (by norm_num)).prod
      (light_data q (-1) (by norm_num))).prod (light_data r (-1) (by norm_num)))

theorem triangle_surfaces (l m p q r : ℝ) (h : p+q+r=1) :
    let U := external p 1 (by norm_num)
    let V := external q 1 (by norm_num)
    let W := external r 1 (by norm_num)
    let U' := external p (-1) (by norm_num)
    let V' := external q (-1) (by norm_num)
    let W' := external r (-1) (by norm_num)
    let f := U.f*V.f*W.f
    let g := U'.f*V'.f*W'.f
    Reads (fun c => (c.window l m).surf f - (c.window l m).surf g) 0 ∧
    Reads (fun c => (c.window l m).surf (vel (triD U V W)) -
      (c.window l m).surf (vel (triD U' V' W'))) 0 ∧
    Reads (fun c => Bulk.surface (c.window l m) f (triD U V W) -
      Bulk.surface (c.window l m) g (triD U' V' W')) 0 :=
  triangle_surfaces_of_pos l m p q r (by rw [h];exact one_pos)

/-- Differentiating only the first leg still gives a vanishing
contact surface. This is useful before summing cyclic routings. -/
theorem slope_surface (l m p q r : ℝ) (h : 0 < p+q+r) :
    let U := external p 1 (by norm_num)
    let V := external q 1 (by norm_num)
    let W := external r 1 (by norm_num)
    let U' := external p (-1) (by norm_num)
    let V' := external q (-1) (by norm_num)
    let W' := external r (-1) (by norm_num)
    Reads (fun c => (c.window l m).surf (vel U.v*V.f*W.f) -
      (c.window l m).surf (vel U'.v*V'.f*W'.f)) 0 := by
  have branch (σ : ℂ) (hs : σ^2 = 1) :
      let f := vel (external p σ hs).v*(external q σ hs).f*(external r σ hs).f
      PlanePoly (p+q+r) σ f ∧ quad f := by
    have a := light_data p σ hs
    have b := light_data q σ hs
    have c := light_data r σ hs
    refine ⟨(a.slope.vel.prod b.field).prod c.field,?_⟩
    have k : quad (vel (external p σ hs).v) := by
      apply a.jet.slope.neg_left.congr_left
      intro x
      simp [logDeriv,vel]
    exact (k.times (((b.jet.cont.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).times
      (((c.jet.cont.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
  obtain ⟨a,b⟩ := branch 1 (by norm_num)
  obtain ⟨c,d⟩ := branch (-1) (by norm_num)
  exact surf_zero l m h a c (b.sub d)

end Clock.Bulk.SK
