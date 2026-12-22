module
public import Clock.RawPair
public import Clock.UniformFutureLimit

/-! The equal hard pair with one future endpoint. The C source runs over
[c.a,c.b], and B stops at precisely c.b. The past Abel prescription stays
unchanged. We control the moving junction rather than interchanging two
conditionally convergent integrals. -/
open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.CommonLate
open InIn
variable {r m : ℝ}

def common (c : Cutoffs) (V : Vacuum r m) (F G : Wave) :=
  limUnder (𝓝[>] 0) (fun e => ∫ T in Ioi (-c.a),
    weightAt e T * OuterCut.raw c V.kernel F G T c.b)

def edge (D : Kernel r (Δ m)) (F G : Wave) (c : Cutoffs) :=
  OuterCut.upper c D F G c.b

/-- Exact discrepancy at a nonzero shared future cutoff, after the
same past average on B as in the sequential calculation. -/
theorem common_eq (c : Cutoffs) (V : Vacuum r m) (F G : Wave)
    (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0) :
    common c V F G = Triangle.outerValue c V F G - edge V.kernel F G c / (2*Δ m) := by
  let q := OuterCut.source c r m F G - edge V.kernel F G c / (2*Δ m)
  have R : OuterCut.Reads (-c.a) (fun T _ => OuterCut.raw c V.kernel F G T c.b) q := by
    apply OuterCut.eval V
      (A := OuterCut.inner c V.kernel.u F - OuterCut.inner c V.kernel.u G)
      (B := OuterCut.inner c V.kernel.v F - OuterCut.inner c V.kernel.v G)
      (C := 0) (D := 0) (neg_pos.mpr c.ha) hm
    intro T ht
    apply Eventually.of_forall
    intro y
    rw [OuterCut.finite c V.kernel F G hab hf hg ht le_rfl c.hb]
    have e : OuterCut.boundary V.kernel 0 0 y = 0 := by simp [OuterCut.boundary,flux]
    rw [e]
    unfold OuterCut.lower q edge
    ring
  obtain ⟨L,k,_,h⟩ := R
  rw [common,Triangle.outerValue_eq c V F G hab hf hg hm]
  apply Tendsto.limUnder_eq
  apply h.congr
  intro e
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T hT
  rw [tendsto_nhds_unique (k T (mem_Ioi.mp hT).le) tendsto_const_nhds]

private def gap (r : ℝ) : Wave := fun x =>
  (external r (-1) (by norm_num)).f x - (external r 1 (by norm_num)).f x

private def slope (r : ℝ) : Wave := fun x =>
  logDeriv (external r (-1) (by norm_num)).v x - logDeriv (external r 1 (by norm_num)).v x

private def gain (r m : ℝ) : Wave := fun x =>
  power (Δ m) x / (x:ℂ)^3 * (Δ m * gap r x + slope r x)
private def loss (r m : ℝ) : Wave := fun x =>
  power (Δ m) x / (x:ℂ)^3 * gap r x

private lemma decay (r m : ℝ) :
    Tendsto (gain r m) future (𝓝 0) ∧ Tendsto (loss r m) future (𝓝 0) := by
  have u := light_jet r (-1) (extNorm r) (by norm_num)
  have v := light_jet r 1 (extNorm r) (by norm_num)
  have d : quad (gap r) := by
    apply (u.value.sub v.value).congr_left
    intro x
    simp only [gap,external,sub_sub_sub_cancel_right]
  have s : quad (slope r) := u.slope.sub v.slope
  exact ⟨quad.decay ((d.const_mul_left (Δ m)).add s) m,quad.decay d m⟩

private lemma edge_eq (D : Kernel r (Δ m)) (F G : Wave) (c : Cutoffs) :
    edge D F G c =
      (turn c.a D.u D.v F c.b - turn c.a D.v D.u G c.b) * gain r m c.b -
      (turn c.a (logDeriv D.du) D.v F c.b - turn c.a (logDeriv D.dv) D.u G c.b) *
        loss r m c.b := by
  have nx := ofReal_ne_zero.mpr c.hb.ne
  simp only [edge,OuterCut.upper,OuterCut.boundary,OuterCut.inner,turn,flux,gain,loss,gap,
    slope,logDeriv]
  field_simp
  ring

/-- The late-time source is bounded. In the past F can grow quadratically,
which includes the velocity source without an absolute-integrability
assumption at past infinity. -/
structure Source (F : Wave) : Prop where
  reg : Bulk.Reg F
  late : BoundedSource (-1) F
  past : pastBound (fun x : ℝ => F x/(x:ℂ)^2)

private lemma inv_bound : pastBound (fun x : ℝ => (1:ℂ)/x) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_le_atBot (-1)] with x hx
  have a : x < 0 := by linarith
  simp only [norm_div,norm_one,norm_real,Real.norm_eq_abs,abs_of_neg a,mul_one]
  exact (div_le_iff₀ (neg_pos.mpr a)).mpr (by linarith)

private lemma early {s : ℝ} {v dv F : Wave} (hv : Free r (Δ m) v dv)
    (bd : BDData r s v dv) (hf : Source F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ -1 → ‖density v F x‖ ≤ C := by
  have b : pastBound (density v F) := by
    have h := (bd.incoming.1.mul hf.past).mul inv_bound
    simp only [one_mul] at h
    apply h.congr_left
    intro x
    unfold density
    ring
  obtain ⟨K,hK⟩ := b.bound
  obtain ⟨a,ha⟩ := eventually_atBot.mp hK
  obtain ⟨J,hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((density_cont hv hf.reg).mono (show Icc a (-1) ⊆ Iio 0 from
      fun _ hx => lt_of_le_of_lt hx.2 (by norm_num)))
  refine ⟨max 0 (max K J),le_max_left _ _,?_⟩
  intro x hx
  apply le_trans _ (le_max_right _ _)
  rcases le_total x a with h|h
  · apply le_trans _ (le_max_left _ _)
    simpa using ha x h
  · exact (hJ x ⟨h,hx⟩).trans (le_max_right _ _)

private def BoundedWindow (f : ℝ → Wave) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, a ≤ b → -1 ≤ b → b < 0 → (-a)*(-b) ≤ 1 → ‖f a b‖ ≤ K

private lemma BoundedWindow.sub {f g : ℝ → Wave} (h : BoundedWindow f) (k : BoundedWindow g) :
    BoundedWindow (fun a => f a - g a) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨D,hD,v⟩ := k
  exact ⟨_,add_nonneg hC hD, fun a b e s t j =>
    (norm_sub_le _ _).trans (add_le_add (u a b e s t j) (v a b e s t j))⟩

private lemma turns {u v F : Wave} (hu : Controlled (-1) u) (hv : Controlled (-1) v)
    (hf : BoundedSource (-1) F) (h : Bulk.Reg (density v F))
    (hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ -1 → ‖density v F x‖ ≤ C) :
    BoundedWindow (fun a => turn a u v F) := by
  obtain ⟨A,hA,hu⟩ := hu
  let w : Wave := fun x => (Real.sqrt ((-x)^3) : ℂ)
  have hw : Controlled (-1) w :=
    ⟨1,one_pos.le,fun x _ _ => by simp [w,abs_of_nonneg (Real.sqrt_nonneg _)]⟩
  obtain ⟨B,hB,vb⟩ := turn_bound hw hv hf
  let g := density v F
  obtain ⟨C,hC,early⟩ := hi
  have ctl {b : ℝ} (hb : b < 0) (h1 : -1 ≤ b) :
      Real.sqrt ((-b)^3)*‖∫ x in (-1)..b, g x‖ ≤ B := by
    simpa [turn,w,norm_mul,abs_of_nonneg (Real.sqrt_nonneg _),g] using vb b h1 hb
  refine ⟨A*(C+B+B),by positivity,?_⟩
  intro a b ab h1 hb hj
  have ha := ab.trans_lt hb
  have it {x y : ℝ} (hx : x < 0) (hy : y < 0) :
      IntervalIntegrable g volume x y := (h.mono (negInterval hx hy)).intervalIntegrable
  change ‖turn a u v F b‖ ≤ _
  rw [turn,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hu b h1 hb) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  change Real.sqrt ((-b)^3)*‖∫ x in a..b, g x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (it ha (by norm_num : (-1:ℝ)<0))
    (it (by norm_num : (-1:ℝ)<0) hb)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  refine add_le_add ?_ (ctl hb h1)
  rcases le_total a (-1) with h2|h2
  · have x : Real.sqrt ((-b)^3) ≤ -b := by
      rw [Real.sqrt_le_iff]
      exact ⟨(neg_pos.mpr hb).le,by
        nlinarith [mul_nonneg (sq_nonneg (-b)) (show 0 ≤ 1+b by linarith)]⟩
    have z : ‖∫ t in a..(-1), g t‖ ≤ C * |(-1)-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le h2] at ht
      exact early t ht.2
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at z
    apply le_trans _ (le_add_of_nonneg_right hB)
    apply (mul_le_mul x z (norm_nonneg _) (neg_pos.mpr hb).le).trans
    calc
      _ = C*((-b)*(-1-a)) := by ring
      _ ≤ C := mul_le_of_le_one_right hC (by nlinarith)
  · rw [intervalIntegral.integral_symm,norm_neg]
    apply le_trans _ (le_add_of_nonneg_left hC)
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (pow_le_pow_left₀ (neg_pos.mpr hb).le (neg_le_neg ab) 3)) (norm_nonneg _)).trans (ctl ha h2)


private lemma edge_bound (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Cutoffs, c.a ≤ c.b → -1 ≤ c.b → (-c.a)*(-c.b) ≤ 1 →
      ‖edge V.kernel F G c‖ ≤ K * (‖gain r m c.b‖ + ‖loss r m c.b‖) := by
  obtain ⟨hu,hdu⟩ := free_control V.free hm (-1)
  obtain ⟨hv,hdv⟩ := free_control V.negative hm (-1)
  have u {f : Wave} (h : Controlled (-1) f) :=
    turns h hv hf.late (density_cont V.negative hf.reg) (early V.negative V.negData hf)
  have v {f : Wave} (h : Controlled (-1) f) :=
    turns h hu hg.late (density_cont V.free hg.reg) (early V.free V.posData hg)
  obtain ⟨A,hA,f⟩ := (u hu).sub (v hv)
  obtain ⟨B,hB,g⟩ := (u hdu).sub (v hdv)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro c hc hb hj
  rw [edge_eq,mul_add]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((f c.a c.b hc hb c.hb hj).trans (le_add_of_nonneg_right hB)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
    ((g c.a c.b hc hb c.hb hj).trans (le_add_of_nonneg_left hA)) (norm_nonneg _))

/-- Comparison before either past average. The difference between B
stopping at the moving C endpoint and B going first to zero tends to
zero. The past endpoints may be fixed, or move on the support of the
regulator. There is no uniformity assumption on the separate integrals. -/
theorem raw_difference (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) {ι : Type} {f : Filter ι}
    (c : ι → Cutoffs) (T : ι → ℝ)
    (hb : Tendsto (fun i => (c i).b) f future)
    (h : ∀ᶠ i in f, (c i).a ≤ (c i).b ∧ -(c i).a ≤ T i ∧ (-(c i).a)*(-(c i).b) ≤ 1) :
    Tendsto (fun i => OuterCut.raw (c i) V.kernel F G (T i) (c i).b -
      limUnder future (OuterCut.raw (c i) V.kernel F G (T i))) f (𝓝 0) := by
  obtain ⟨K,hK,b⟩ := edge_bound V hm hf hg
  have hz : Tendsto (fun i => edge V.kernel F G (c i)) f (𝓝 0) := by
    have hv := ((((decay r m).1.comp hb).norm.add ((decay r m).2.comp hb).norm).const_mul K)
    rw [norm_zero,add_zero,mul_zero] at hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hv
    filter_upwards [h,hb.eventually (mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)))] with i hi hl
    exact b _ hi.1 (le_of_lt hl) hi.2.2
  have d := hz.neg.div_const (2*Δ m)
  rw [neg_zero,zero_div] at d
  apply d.congr'
  filter_upwards [h] with i hi
  have z := OuterCut.boundary_zero V.kernel (OuterCut.inner (c i) V.kernel.v F)
    (-OuterCut.inner (c i) V.kernel.u G) hm
  have l := ((z.const_sub (OuterCut.lower (c i) V.kernel F G (T i))).div_const
    (2*Δ m)).const_add (OuterCut.source (c i) r m F G)
  have a : Tendsto (OuterCut.raw (c i) V.kernel F G (T i)) future
      (𝓝 (OuterCut.source (c i) r m F G + (OuterCut.lower (c i) V.kernel F G (T i) - 0)/(2*Δ m))) := by
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (c i).hb)] with y hy hy'
    exact (OuterCut.finite (c i) V.kernel F G hi.1 hf.reg hg.reg hi.2.1 (le_of_lt hy') hy).symm
  rw [a.limUnder_eq,OuterCut.finite (c i) V.kernel F G hi.1 hf.reg hg.reg hi.2.1 le_rfl (c i).hb]
  unfold edge
  ring

private lemma regular_edge (D : Kernel r (Δ m)) {F G : Wave}
    (hf : Source F) (hg : Source G) : Regular (edge D F G) := by
  intro e a _ ha hs
  have z : ContinuousOn (sampleAt (edge D F G) a) (uIcc a a⁻¹) := by
    let b := -a
    have hb : b < 0 := neg_lt_zero.mpr ha
    have int (f : Wave) (h : Bulk.Reg f) :
        ContinuousOn (fun t => ∫ y in -t..b, f y) (uIcc a a⁻¹) := by
      intro t ht
      have nt := neg_lt_zero.mpr (pos ha hs ht)
      exact ((intervalIntegral.integral_hasDerivAt_left
        (h.mono (negInterval nt hb)).intervalIntegrable
        (h.stronglyMeasurableAtFilter isOpen_Iio (-t) nt)
        (h.continuousAt (Iio_mem_nhds nt))).scomp t
        (hasDerivAt_id' t).neg).continuousAt.continuousWithinAt
    have j (u v : Wave) : ContinuousOn (fun t =>
        turn (-t) u D.v F b - turn (-t) v D.u G b) (uIcc a a⁻¹) :=
      (continuousOn_const.mul (int _ (density_cont D.hv hf.reg))).sub
        (continuousOn_const.mul (int _ (density_cont D.hu hg.reg)))
    have k := ((j D.u D.v).mul (continuousOn_const (c := gain r m b))).sub
      ((j (logDeriv D.du) (logDeriv D.dv)).mul (continuousOn_const (c := loss r m b)))
    apply k.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩,edge_eq]
    rfl
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul z).intervalIntegrable

/-- The moving future surface vanishes uniformly on the whole support
of the past-cutoff average, including its endpoint mass. -/
theorem edge_zero (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) : Reads (edge V.kernel F G) 0 := by
  obtain ⟨K,hK,h⟩ := edge_bound V hm hf hg
  have hn : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with a ha using neg_lt_zero.mpr ha
  have hv : Tendsto (fun a : ℝ => K * (‖gain r m (-a)‖ + ‖loss r m (-a)‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((decay r m).1.comp hn).norm.add ((decay r m).2.comp hn).norm).const_mul K)
  refine ⟨regular_edge V.kernel hf hg,fun _ => 0,?_,tendsto_const_nhds⟩
  intro e he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hv
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  have pa := mem_Ioi.mp ha
  have la := mem_Iio.mp hs
  apply average_bound he pa la (by positivity)
  intro t ht
  rw [sampleAt,dite_eq_left ⟨pa,pos pa la ht⟩]
  rw [uIcc_of_le (la.trans ((one_lt_inv₀ pa).mpr la)).le] at ht
  apply h _ (neg_le_neg ht.1) (neg_le_neg la.le)
  simpa [pa.ne'] using mul_le_mul_of_nonneg_right ht.2 pa.le

def velocitySource (l r : ℝ) (s : ℂ) (hs : s^2=1) (d h : ℂ) : Wave :=
  (-2*d*l*h) • (power (ix l)*vel (external r s hs).v)

private lemma phase_one (l x : ℝ) (hx : x < 0) : ‖power (ix l) x‖ = 1 := by
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simp [ix]

theorem charge_ok (l r : ℝ) (s : ℂ) (hs : s^2=1) : Source (phaseSource l r s hs) := by
  refine ⟨regular_source l r s hs,bounded_charge (-1) l r s hs,?_⟩
  obtain ⟨j,e⟩ : ∃ j : ℝ, s = (j:ℂ) := by
    rcases sq_eq_one_iff.mp hs with a|a
    · exact ⟨1,by simpa using a⟩
    · exact ⟨-1,by simpa using a⟩
  subst s
  have b : pastBound (fun x : ℝ => (external r j hs).f x/(x:ℂ)^2) := by
    have k := (light_incoming r j (extNorm r) hs).1.mul inv_bound
    simp only [one_mul] at k
    apply k.congr_left
    intro x
    unfold external
    ring
  obtain ⟨K,hK⟩ := b.bound
  apply IsBigO.of_bound K
  filter_upwards [eventually_lt_atBot 0,hK] with x hx hk
  simpa only [phaseSource,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,norm_div,norm_mul,
    phase_one l x hx,norm_neg,norm_I,one_mul] using hk

theorem velocity_ok (l r : ℝ) (s : ℂ) (hs : s^2=1) (d h : ℂ) :
    Source (velocitySource l r s hs d h) := by
  refine ⟨cneutral ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l 0)
    (external r s hs) d l h,?_,?_⟩
  · have f : Continuous (vel (external r s hs).v) := by
      unfold vel
      simp only [external,light,plane]
      fun_prop
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f.continuousOn (s := Icc (-1) 0))
    refine ⟨‖-2*d*l*h‖ * max 0 C,by positivity,?_⟩
    intro x ha hx
    simp only [velocitySource,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,norm_mul,
      phase_one l x hx,one_mul]
    exact mul_le_mul_of_nonneg_left ((hC x ⟨ha,hx.le⟩).trans (le_max_right 0 C)) (by positivity)
  · obtain ⟨j,e⟩ : ∃ j : ℝ, s = (j:ℂ) := by
      rcases sq_eq_one_iff.mp hs with a|a
      · exact ⟨1,by simpa using a⟩
      · exact ⟨-1,by simpa using a⟩
    subst s
    apply IsBigO.of_bound (‖-2*d*l*h‖ * ‖(r:ℂ)^2‖ * ‖extNorm r‖)
    filter_upwards [eventually_lt_atBot 0] with x hx
    have eq : velocitySource l r j hs d h x/(x:ℂ)^2 =
        -(-2*d*l*h) * power (ix l) x * (r:ℂ)^2 * plane r j (extNorm r) x := by
      have nx := ofReal_ne_zero.mpr hx.ne
      simp only [velocitySource,external,light,vel,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      field_simp
    rw [eq]
    simp [phase_one l x hx,plane,Complex.norm_exp]

/-- The two placements of the external leg have the same integral. -/
def commonBare (l : ℝ) (V : Vacuum r m) (c : Cutoffs) :=
  -(4*(r:ℂ)^6) * common c V
    (charge (c.window l m) (external r (-1) (by norm_num)))
    (charge (c.window l m) (external r 1 (by norm_num)))

def commonDerivative (l : ℝ) (V : Vacuum r m) (d h : ℂ) (c : Cutoffs) :=
  -(4*(r:ℂ)^6) * common c V
    (neutral (c.window l m) (external r (-1) (by norm_num)) d l h)
    (neutral (c.window l m) (external r 1 (by norm_num)) d l h)

open PairFlux

private theorem move_to_common (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) (k z : ℂ)
    (hr : Reads (fun c => k * (-(4*(r:ℂ)^6) * Triangle.outerValue c V F G +
      -(4*(r:ℂ)^6) * Triangle.outerValue c V F G)) z) :
    Reads (fun c => k * (-(4*(r:ℂ)^6) * common c V F G +
      -(4*(r:ℂ)^6) * common c V F G)) z := by
  have p := hr.add ((edge_zero V hm hf hg).scale (k * (4*(r:ℂ)^6) * 2 / (2*Δ m)))
  rw [mul_zero,add_zero] at p
  apply reads_window p
  intro c hc
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,common_eq c V F G hc hf.reg hg.reg hm]
  ring

theorem read_common_M (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d : ℂ) :
    Reads (fun c => -Bulk.cubic d l * (commonBare l V c + commonBare l V c))
      (Clock.M d (ix l) (Δ m) * PairFlux.contact (l+m) r) :=
  move_to_common V hm (charge_ok l r (-1) (by norm_num)) (charge_ok l r 1 (by norm_num))
    (-Bulk.cubic d l) _ (read_raw_M l V hm d)

theorem read_common_N (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d h : ℂ) :
    Reads (fun c => -Bulk.cubic d l * (commonDerivative l V d h c + commonDerivative l V d h c))
      (Clock.N d (ix l) (Δ m) h * PairFlux.contact (l+m) r) :=
  move_to_common V hm (velocity_ok l r (-1) (by norm_num) d h) (velocity_ok l r 1 (by norm_num) d h)
    (-Bulk.cubic d l) _ (read_raw_N l V hm d h)

end Clock.Bulk.SK.CommonLate
