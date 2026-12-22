module
public import Clock.Waveforms

/-! Quantitative soft errors on the two regulated outer vertices.
The soft mixing endpoints are removed first. The outer Abel parameter
and late cutoff can subsequently vary with the soft momentum. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open BD.Schlafli

variable {l m k e b : ℝ} {c : ℂ} {P Q : Wave}

private lemma real_pow {z : ℂ} {x : ℝ} (hx : 0 < x) :
    conj ((x:ℂ)^z) = (x:ℂ)^(conj z) := by
  rw [cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hx.le,Real.pi_ne_zero.symm]),conj_ofReal]

/-- The Wightman piece inherits the quadratic error of each heavy mode.
Both coefficients are the physical finite parts on the two branches. -/
lemma wightman_quad (H : Vacuum 1 m) (hl : 0 < l) (hm : m ≠ 0) :
    quad (fun t => W H l t / power (3/2) t - oscillations 1 m (BD.g l m) t) := by
  let d : Wave := fun t => H.u t / power (3/2) t - leading m (-1*t)
  have q : quad d := by
    have a : Tendsto (fun t : ℝ => -t) future (𝓝[>] 0) := by
      simpa using (tendsto_neg_nhdsLT (a := (0:ℝ)))
    apply ((quadratic_error hm).comp_tendsto a).congr'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hn : power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr
        (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))
      simp only [Function.comp_apply,d,(mode_eq H.pos hm H.free H.field).1 ht,
        mode,mul_div_cancel_left₀ _ hn,neg_one_mul]
    · exact .of_forall fun _ => neg_sq _
  have qc : quad (fun t => conj (d t)) := by
    obtain ⟨C,_,h⟩ := q.exists_pos
    apply IsBigO.of_bound C
    simpa only [RCLike.norm_conj] using h.bound
  have hf (y : ℝ) : greenMix H l y = BD.g l m y := by
    simpa using greenMix_eval H l hm hl y
  rw [← show greenMix H l = _ from funext hf]
  apply ((qc.const_mul_left (incomingMoment H l)).sub (q.const_mul_left (outgoingMoment H l))).congr'
    _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : W H l t = conj (H.u t)*incomingMoment H l - H.u t*outgoingMoment H l := by
    simp only [W,wightman,Vacuum.kernel,incomingMoment,outgoingMoment,Vacuum.v]
    ring
  have a (y : ℝ) : conj (ix y) = ix (-y) := by simp [ix]
  rw [e]
  simp only [d,leading,oscillations,greenMix,power,neg_one_mul,map_div₀,map_sub,map_add,map_mul,
    real_pow (neg_pos.mpr (mem_Iio.mp ht)),map_ofNat,a,neg_neg]
  ring

private lemma envelope {t : ℝ} (ht : t < 0) :
    ‖power (3/2) t‖ * Real.sqrt (-t) = t^2 := by
  have hp := neg_pos.mpr ht
  rw [power,norm_cpow_eq_rpow_re_of_pos hp,Real.sqrt_eq_rpow,← Real.rpow_add hp,
    show ((3:ℂ)/2).re + 1/2 = 2 by norm_num, Real.rpow_two,neg_sq]

/-- A single constant works on the whole negative time axis. Near
zero the retarded residual is quadratic in time before removing the
3/2 envelope. At early times use the linear bound from the BD data. -/
def SoftBound (l m : ℝ) (c : ℂ) (P : Wave) (C : ℝ) : Prop :=
  ∀ k t : ℝ, 0 < k → t < 0 → ‖softError l m c P k t‖ ≤ C * Real.sqrt k * t^2

private lemma bound_of_quad (H : Vacuum 1 m) (hl : 0 < l) (hm : m ≠ 0)
    (h : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P)
    {R : Wave} (hr : quad R)
    (hw : ∀ t, t < 0 → P t = c * W H l t + (localTerm (-l) m I (extNorm 1) t + R t)) :
    ∃ C : ℝ, 0 ≤ C ∧ SoftBound l m c P C := by
  have p : bounded (power (3/2)) := by
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with t ht
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht.2),norm_one,one_mul]
    exact Real.rpow_le_one (neg_pos.mpr ht.2).le (by linarith [ht.1]) (by norm_num)
  have a : quad (fun t => power (3/2) t * gap l m c P t) := by
    apply (((p.times (wightman_quad H hl hm)).const_mul_left c).add hr).congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr
      (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))
    simp only [gap,hw t ht]
    field_simp
    ring
  obtain ⟨A,hA,d⟩ := a.exists_pos
  obtain ⟨x,hx,v⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp d.bound
  obtain ⟨B,g⟩ := gap_bound l m c h hp
  have hx' := neg_pos.mpr (mem_Iio.mp hx)
  let C := max A (|B|/Real.sqrt (-x))
  have global (t : ℝ) (ht : t < 0) : ‖gap l m c P t‖ ≤ C * Real.sqrt (-t) := by
    rcases le_or_gt t x with b | b
    · refine (g t ht).trans ((le_abs_self B).trans ?_)
      have j := Real.sqrt_pos.mpr hx'
      exact ((div_le_iff₀ j).mp (le_max_right A (|B|/Real.sqrt (-x)))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg b))
          (hA.le.trans (le_max_left _ _)))
    · have e : ‖power (3/2) t * gap l m c P t‖ ≤ A * ‖t^2‖ := v (show t ∈ Ioo x 0 from ⟨b,ht⟩)
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at e
      have hn : power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr
        (.inl (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'))
      apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn)).mp
      rw [mul_left_comm _ C,envelope ht]
      exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine ⟨C,hA.le.trans (le_max_left _ _),?_⟩
  intro k t hk ht
  rw [softError_eq l m c P hk ht,norm_mul]
  apply (mul_le_mul_of_nonneg_left (global (k*t) (mul_neg_of_pos_of_neg hk ht)) (norm_nonneg _)).trans
  rw [← mul_neg,Real.sqrt_mul hk.le]
  exact le_of_eq (by rw [← envelope ht]; ring)

/-- The pair of physical soft lines for every momentum, with a common
error constant depending on λ, μ and the coupling only. -/
def RegulatedLines (l m : ℝ) (c : ℂ) (P Q : Wave) : Prop :=
  ∀ {k : ℝ} (H : Vacuum k m) {ι : Type} {f : Filter ι} (D : ι → Cutoffs),
    Tendsto (fun i => (D i).a) f atBot → Tendsto (fun i => (D i).b) f future →
    ∀ x : ℝ, x < 0 →
    let F := total k l m c (-1) (by norm_num)
    let G := total k l m c 1 (by norm_num)
    Tendsto (fun i => plus H.kernel (D i).a (D i).b F G x) f (𝓝 (rescale k l P x)) ∧
    Tendsto (fun i => minus H.kernel (D i).a (D i).b F G x) f (𝓝 (rescale k l Q x))

theorem physical_bound (hl : 0 < l) (hm : m ≠ 0) (c : ℂ) :
    ∃ (P Q : Wave) (C : ℝ), RegulatedLines l m c P Q ∧
      linearGrowth P ∧ linearGrowth Q ∧
      reads 1 l m c (BD.g l m) P ∧ reads 1 l m c (BD.g l m) Q ∧
      0 ≤ C ∧ SoftBound l m c P C ∧ SoftBound l m c Q C := by
  obtain ⟨P,Q,a,b,p,q,w⟩ := physical_lines l m c hl hm
  have i : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have j : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  let H := vacuum one_pos hm
  have e := w H path (i.comp path_limit) (j.comp path_limit)
  simp only [rescale,dilation,ofReal_one,one_cpow,one_mul] at e
  obtain ⟨R,S,r,s,_,_,v⟩ := full_mixing l c path (i.comp path_limit) (j.comp path_limit) H hm
  obtain ⟨A,hA,g⟩ := bound_of_quad H hl hm a p r
    (fun t ht => tendsto_nhds_unique (e t ht).1 (v t ht).1)
  obtain ⟨B,hB,h⟩ := bound_of_quad H hl hm b q s
    (fun t ht => tendsto_nhds_unique (e t ht).2 (v t ht).2)
  have aux {F : Wave} {D : ℝ} (h : SoftBound l m c F D) (hd : D ≤ max A B) :
      SoftBound l m c F (max A B) := by
    intro k t hk ht
    exact (h k t hk ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (sq_nonneg _))
  exact ⟨P,Q,max A B,w,a,b,p,q,hA.trans (le_max_left _ _),
    aux g (le_max_left _ _),aux h (le_max_right _ _)⟩

private lemma invSq (hb : b < 0) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Iic b) ∧
    (∫ t in Iic b, (t^2)⁻¹) = 1/(-b) := by
  have c : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Iic b) :=
    (continuousOn_id.pow 2).inv₀ fun _ ht => pow_ne_zero _ (lt_of_le_of_lt ht hb).ne
  have d (t : ℝ) (ht : t ∈ Iic b) :
      HasDerivAt (fun x : ℝ => -x⁻¹) ((t^2)⁻¹) t := by
    exact ((hasDerivAt_inv (lt_of_le_of_lt ht hb).ne).neg).congr_deriv (neg_neg _)
  have i : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Iic b) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_bounded (-b⁻¹) b _
      (tendsto_id (x := atBot))
    · filter_upwards [eventually_le_atBot b] with x hx
      have r : uIcc x b ⊆ Iic b := by rw [uIcc_of_le hx];exact Icc_subset_Iic_self
      simp only [id_eq,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg (_ : ℝ))]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => d t (r ht))
        (c.mono r).intervalIntegrable]
      exact sub_le_self _ (neg_nonneg.mpr (inv_nonpos.mpr (hx.trans hb.le)))
    · exact fun _ => (c.mono Icc_subset_Iic_self).integrableOn_Icc.mono Ioc_subset_Icc_self le_rfl
  refine ⟨i,?_⟩
  rw [integral_Iic_of_hasDerivAt_of_tendsto' d i (tendsto_inv_atBot_zero.neg)]
  simp [one_div]

private def outerMajorant (e t : ℝ) :=
  (t^2)⁻¹ + (2/e)*Real.exp (e/2*t)

/-- The past costs at most 4/e² and the future costs 1/|b|, without
multiplying the two regulator losses. -/
def regulatorLoss (e b : ℝ) := 1/(-b) + 4/e^2

private lemma outerIntegral (he : 0 < e) (hb : b < 0) :
    IntegrableOn (outerMajorant e) (Iic b) ∧
    (∫ t in Iic b, outerMajorant e t) ≤ regulatorLoss e b := by
  obtain ⟨i,v⟩ := invSq hb
  have j : Integrable (fun t => Real.exp (e/2*t)) (volume.restrict (Iic b)) :=
    integrableOn_exp_mul_Iic (half_pos he) _
  refine ⟨i.add (j.const_mul _),?_⟩
  unfold outerMajorant regulatorLoss
  rw [integral_add i (j.const_mul _),v,integral_const_mul,integral_exp_mul_Iic (half_pos he)]
  apply add_le_add_right
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (half_pos he).le hb.le)
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (half_pos he).le)
    (by positivity : 0 ≤ 2/e)).trans
  exact le_of_eq (by ring)

private lemma majorize {x : ℝ} (he : 0 < e) (hx : 0 < x) :
    Real.exp (e*(-x)) * (1+x)^3 / x^2 ≤ 4 * outerMajorant e (-x) := by
  have a : (1+x)^3 ≤ 4 * (1+x^3) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-x)) (by positivity : 0 ≤ 1+x)]
  have p := Real.exp_pos (e*(-x))
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos he.le (neg_nonpos.mpr hx.le))
  have t : Real.exp (e*(-x)) * x ≤ (2/e)*Real.exp (e/2*(-x)) := by
    have u : x ≤ (2/e)*Real.exp (e/2*x) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      linarith [Real.add_one_le_exp (e/2*x)]
    apply (mul_le_mul_of_nonneg_left u p.le).trans
    rw [mul_left_comm,← Real.exp_add,show e*(-x)+e/2*x=e/2*(-x) by ring]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a p.le) (sq_nonneg x)).trans
  rw [show Real.exp (e*(-x)) * (4*(1+x^3)) / x^2 =
    4*(Real.exp (e*(-x)) * (x^2)⁻¹ + Real.exp (e*(-x))*x) by field_simp,
    outerMajorant,neg_sq]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (by positivity) h) t) (by norm_num)

def legSize (p : ℝ) := (1+|p|)*‖extNorm p‖

private lemma legBound (p : ℝ) (s : ℂ) (hs : s^2=1) {t : ℝ} (ht : t < 0) :
    ‖leg p s hs t‖ ≤ legSize p * (1 + -t) := by
  have u : ‖exp (-I*p*s*t)‖ = 1 := by
    rcases sq_eq_one_iff.mp hs with e|e <;> simp [e,norm_exp]
  have v : ‖s‖ = 1 := by
    rcases sq_eq_one_iff.mp hs with e|e <;> simp [e]
  simp only [leg,external,light,plane,legSize,norm_mul,u,mul_one]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
  rw [mul_right_comm _ ‖extNorm p‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [norm_one,norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_of_neg ht,v,one_mul]
  linarith [abs_nonneg p]

private lemma integrandBound {C T₀ : ℝ} {T : Wave} (he : 0 < e) (hk : 0 < k)
    (p q : ℝ) (s : ℂ) (hs : s^2=1)
    (hC : 0 ≤ C) (hT : 0 ≤ T₀) (h : SoftBound l m c P C)
    (w : ∀ t, t < 0 → ‖T t‖ ≤ T₀ * (1 + -t)) {t : ℝ} (ht : t < 0) :
    ‖hardWeight l e (leg p s hs) (leg q s hs) T t * softError l m c P k t‖ ≤
      (4 * C * legSize p * legSize q * T₀ * Real.sqrt k) * outerMajorant e t := by
  have n := neg_pos.mpr ht
  have u : ‖power (ix l) t‖ = 1 := by
    rw [power,norm_cpow_eq_rpow_re_of_pos n]
    simp [ix]
  have a : 0 ≤ legSize p := by unfold legSize; positivity
  have b : 0 ≤ legSize q := by unfold legSize; positivity
  have z := mul_le_mul (mul_le_mul (legBound p s hs ht) (legBound q s hs ht)
    (norm_nonneg _) (by positivity)) (w t ht) (norm_nonneg _) (by positivity)
  simp only [hardWeight,norm_mul,u,mul_one,norm_div,norm_exp,← ofReal_mul,ofReal_re,
    norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht]
  apply (mul_le_mul
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (Real.exp_pos _).le)
      (by positivity : 0 ≤ (-t)^4)) (h k t hk ht) (norm_nonneg _) (by positivity)).trans
  have d := mul_le_mul_of_nonneg_left (majorize he n)
    (by positivity : 0 ≤ C * legSize p * legSize q * T₀ * Real.sqrt k)
  rw [neg_neg] at d
  convert d using 1
  · field_simp
  · ring

/-- The bound includes the actual branch integral and its absolute
integrability, before taking the difference of the two SK branches. -/
theorem branch_bound {C T₀ : ℝ} {T : Wave} (he : 0 < e) (hb : b < 0) (hk : 0 < k)
    (p q : ℝ) (s : ℂ) (hs : s^2=1) (hC : 0 ≤ C) (hT : 0 ≤ T₀)
    (h : SoftBound l m c P C) (g : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P)
    (v : linearGrowth T) (w : ∀ t, t < 0 → ‖T t‖ ≤ T₀ * (1 + -t)) :
    IntegrableOn (fun t => hardWeight l e (leg p s hs) (leg q s hs) T t *
      softError l m c P k t) (Iic b) ∧
    ‖branchError l m c e b p q P T s hs k‖ ≤
      4 * C * legSize p * legSize q * T₀ * Real.sqrt k * regulatorLoss e b := by
  refine ⟨(global_limit l m c g hp measurableSet_Iic (Iic_subset_Iio.mpr hb) _
    (hard_integrable l he hb (leg_growth p s hs) (leg_growth q s hs) v)).1 k hk,?_⟩
  obtain ⟨i,j⟩ := outerIntegral he hb
  unfold branchError
  let K := 4 * C * legSize p * legSize q * T₀ * Real.sqrt k
  have hi : Integrable (outerMajorant e) (volume.restrict (Iic b)) := i
  refine (norm_integral_le_of_norm_le (hi.const_mul K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact integrandBound he hk p q s hs hC hT h w (lt_of_le_of_lt ht hb)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left j (by unfold K legSize; positivity)

/-- The SK differences for the two and three light legs, in the units
of softError. Both late frequencies have been retained in the subtraction. -/
def pairError (l m : ℝ) (c : ℂ) (P Q : Wave) (p q k e b : ℝ) :=
  branchError l m c e b p q P (fun _ => 1) (-1) (by norm_num) k -
  branchError l m c e b p q Q (fun _ => 1) 1 (by norm_num) k

def tripleError (l m : ℝ) (c : ℂ) (P Q : Wave) (p q r k e b : ℝ) :=
  branchError l m c e b p q P (leg r (-1) (by norm_num)) (-1) (by norm_num) k -
  branchError l m c e b p q Q (leg r 1 (by norm_num)) 1 (by norm_num) k

def OuterBound (l m : ℝ) (c : ℂ) (P Q : Wave) (C : ℝ) : Prop :=
  ∀ p q r k e b : ℝ, 0 < k → 0 < e → b < 0 →
    ‖pairError l m c P Q p q k e b‖ ≤
      8 * C * legSize p * legSize q * (Real.sqrt k * regulatorLoss e b) ∧
    ‖tripleError l m c P Q p q r k e b‖ ≤
      8 * C * legSize p * legSize q * legSize r * (Real.sqrt k * regulatorLoss e b)

theorem outer_bound {C : ℝ} (hC : 0 ≤ C)
    (g : linearGrowth P) (j : linearGrowth Q)
    (hp : reads 1 l m c (BD.g l m) P) (hq : reads 1 l m c (BD.g l m) Q)
    (u : SoftBound l m c P C) (v : SoftBound l m c Q C) :
    OuterBound l m c P Q C := by
  intro p q r k e b hk he hb
  have a (t : ℝ) (ht : t < 0) : ‖(1:ℂ)‖ ≤ (1:ℝ) * (1 + -t) := by
    rw [norm_one]; linarith
  have d : 0 ≤ legSize r := by unfold legSize; positivity
  have f {T₀ : ℝ} {T : Wave} (ht : 0 ≤ T₀) (wt : linearGrowth T) :=
    branch_bound he hb hk p q (-1) (by norm_num) hC ht u g hp wt
  have h {T₀ : ℝ} {T : Wave} (ht : 0 ≤ T₀) (wt : linearGrowth T) :=
    branch_bound he hb hk p q 1 (by norm_num) hC ht v j hq wt
  constructor
  · unfold pairError
    apply (norm_sub_le _ _).trans
    apply (add_le_add (f zero_le_one unit_growth a).2 (h zero_le_one unit_growth a).2).trans
    exact le_of_eq (by ring)
  · unfold tripleError
    apply (norm_sub_le _ _).trans
    apply (add_le_add
      (f d (leg_growth r (-1) (by norm_num)) (fun _ => legBound _ _ _)).2
      (h d (leg_growth r 1 (by norm_num)) (fun _ => legBound _ _ _)).2).trans
    exact le_of_eq (by ring)

def Joint (l m : ℝ) (c : ℂ) (P Q : Wave) : Prop :=
  ∀ {ι : Type} {f : Filter ι} (p q r : ℝ) (k e b : ι → ℝ),
    (∀ᶠ i in f, 0 < k i ∧ 0 < e i ∧ b i < 0) →
    Tendsto (fun i => Real.sqrt (k i) * regulatorLoss (e i) (b i)) f (𝓝 0) →
    Tendsto (fun i => pairError l m c P Q p q (k i) (e i) (b i)) f (𝓝 0) ∧
    Tendsto (fun i => tripleError l m c P Q p q r (k i) (e i) (b i)) f (𝓝 0)

theorem OuterBound.joint {C : ℝ} (h : OuterBound l m c P Q C) : Joint l m c P Q := by
  intro ι f p q r k e b he ht
  have a := ht.const_mul (8*C*legSize p*legSize q)
  have d := ht.const_mul (8*C*legSize p*legSize q*legSize r)
  rw [mul_zero] at a d
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ a
    filter_upwards [he] with i hi using (h p q r _ _ _ hi.1 hi.2.1 hi.2.2).1
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ d
    filter_upwards [he] with i hi using (h p q r _ _ _ hi.1 hi.2.1 hi.2.2).2

/-- One admissible path is k = x⁶, e = x, b = −x as x → 0⁺. -/
theorem joint_example :
    Tendsto (fun x : ℝ => Real.sqrt (x^6) * regulatorLoss x (-x)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have g := (h.pow 2).add (h.const_mul 4)
  norm_num at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := mem_Ioi.mp hx
  rw [show x^6=(x^3)^2 by ring, Real.sqrt_sq (by positivity),regulatorLoss,neg_neg]
  field_simp

end Clock.Bulk.SoftRetarded

namespace Clock.Paper
open Bulk.SoftRetarded

/-- At any fixed mass scale, for both SK branches and all positive soft
momenta, including paths which remove the two outer regulators together. -/
def UniformSoft (c l m : ℝ) : Prop :=
  ∀ n : ℝ, 0 < n →
    let w := n*l
    let y := n*m
    ∃ (P Q : Wave) (C : ℝ), RegulatedLines w y c P Q ∧
      reads 1 w y c (BD.g w y) P ∧ reads 1 w y c (BD.g w y) Q ∧
      0 ≤ C ∧ SoftBound w y c P C ∧ SoftBound w y c Q C ∧
      OuterBound w y c P Q C ∧ Joint w y c P Q

theorem uniform_soft (c l m : ℝ) (hm : 0 < m) (hl : 0 < l) : UniformSoft c l m := by
  intro n hn w y
  obtain ⟨P,Q,C,f,g,j,p,q,hC,u,v⟩ :=
    physical_bound (mul_pos hn hl) (mul_pos hn hm).ne' c
  have a := outer_bound hC g j p q u v
  exact ⟨P,Q,C,f,p,q,hC,u,v,a,a.joint⟩

end Clock.Paper
