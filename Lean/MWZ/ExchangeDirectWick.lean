module
public import MWZ.ExchangeBoxWick
public import MWZ.ExchangeReference
/-! Appendix B, class (d). Keep the soft momentum nonzero in the Wick
entry. Subtract the constant hard Taylor term on the SK sum. Compare
the resulting full-time integral at positive damping with the averaged
`placedD` used in the finite-parameter theorem. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r y z v e x q : ℝ} (h : EOM p g pot f u) (hp : Physical p P)
  (ha : p.α ≠ 0) (hv : v^2=p.m^2)

def externalWeight (p : Model) (r y z : ℝ) (a : Bool) (x : ℝ) : ℂ :=
  -MWZ.sign a * Bulk.power (ix p.l) x *
    ((Dyson.leg r a).f x * (Dyson.leg y a).f x * (Dyson.leg z a).f x)

def inputs (K : Mom) (r y z : ℝ) : Prop :=
  mag (K 0) = r ∧ mag (K 1) = y ∧ mag (K 2) = z ∧ 0 < r ∧ 0 < y ∧ 0 < z

lemma on_cycle (k : Triplet K r y z) : inputs (cycle (cycle K)) r y z :=
  ⟨k.R.R,k.R.T,k.R.U,k.R.pr,k.R.pt,k.R.pu⟩

include ha in
lemma place_weight (k : inputs K r y z) (a : Bool) (hx : x<0) :
    ((p.Λ:ℂ)^3/p.α) * HD p K true ![a] ![x] = externalWeight p r y z a x := by
  obtain ⟨rfl,rfl,rfl,hr,hy,hz⟩ := k
  have m := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp [HD,ins,Window.factor,Window.charge,Attach.light _ hr,Attach.light _ hy,
    Attach.light _ hz,Link.phase_eq _ _ hx,externalWeight]
  field_simp
  ring_nf
  rw [I_sq]
  ring

include h hp ha in
lemma d_at (k : inputs K r y z) (a : Bool) (hx : x<0) (hq : 0<q) :
    ((p.Λ:ℂ)^3/p.α) * Boxes.dTerm p (f 0) K ![a] ![x] q =
    externalWeight p r y z a x * centered p a x q := by
  have d : Boxes.dTerm p (f 0) K ![a] ![x] q =
      HD p K true ![a] ![x] * centered p a x q := by
    apply ExchangeBox.peel_eq hp hx hq a
    exact reduceD h (k := Attach.route K q) (by change 0<mag (ray q);rwa [radial hq]) true ![a] ![x]
  rw [d,← mul_assoc,place_weight ha k a hx]

def regulated (p : Model) (B : ℂ) (K : Mom) (e q x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) *
    (Boxes.dTerm p B K ![false] ![x] q + Boxes.dTerm p B K ![true] ![x] q) +
  (extNorm (mag (K 0)) * extNorm (mag (K 1)) * extNorm (mag (K 2))) *
    ExchangeReference.ref p q x

include h hp ha in
lemma regulated_eq (k : inputs K r y z) (hx : x<0) (hq : 0<q) :
    regulated p (f 0) K e q x =
    three p false r y z e x * centered p false x q +
    three p true r y z e x * centered p true x q := by
  rw [regulated,mul_assoc _ ((p.Λ:ℂ)^3/p.α),mul_add ((p.Λ:ℂ)^3/p.α),
    d_at h hp ha k false hx hq,d_at h hp ha k true hx hq]
  simp only [three,subtracted,externalWeight,ExchangeReference.ref,ExchangeReference.both,
    MWZ.sign,ite_true,Bool.false_eq_true,ite_false,k.1,k.2.1,k.2.2.1]
  ring

def density (p : Model) (B : ℂ) (K : Mom) (v x : ℝ) :=
  (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) *
    (directTerm p B K v false x + directTerm p B K v true x)

include h hp ha hv in
lemma density_eq (k : inputs K r y z) (hx : x<0) :
    InIn.damping e (-x) * density p (f 0) K v x =
    three p false r y z e x * wave p v x + three p true r y z e x * wave p v x := by
  have t (a : Bool) : directTerm p (f 0) K v a x = HD p K true ![a] ![x] * wave p v x :=
    (readD h hp ha hv K ![a] ![x] hx).limUnder_eq
  rw [density,t,t,mul_assoc _ ((p.Λ:ℂ)^3/p.α),mul_add ((p.Λ:ℂ)^3/p.α),
    ← mul_assoc ((p.Λ:ℂ)^3/p.α),← mul_assoc ((p.Λ:ℂ)^3/p.α) (HD _ _ _ ![true] _),
    place_weight ha k false hx,place_weight ha k true hx]
  simp only [three,subtracted,externalWeight,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma from_window {W : Wave} (hw : Bulk.Reg W)
    (i : IntegrableOn (fun t => InIn.damping e (-t)*W t) (Iio 0)) :
    Tendsto (SK.observation (fun w => ∫ t in w.a..w.b, W t) e) pos0
      (𝓝 (∫ t in Iio (0:ℝ), InIn.damping e (-t)*W t)) := by
  let F := fun t => InIn.damping e (-t)*W t
  let J := fun a : ℝ => Ioc (-a⁻¹) (-a)
  have h₁ : Tendsto (fun a => ∫ t in Iio (0:ℝ), (J a).indicator F t)
      pos0 (𝓝 (∫ t in Iio (0:ℝ), F t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
      (.of_forall fun a => i.aestronglyMeasurable.indicator measurableSet_Ioc)
      (.of_forall fun a => .of_forall fun t => norm_indicator_le_norm_self _ _) i.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have c := neg_pos.mpr (mem_Iio.mp ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (-t)),
      Ioo_mem_nhdsGT c] with a ha ha'
    exact (indicator_of_mem (show t ∈ J a from ⟨by linarith,by linarith [ha'.2]⟩) F).symm
  apply h₁.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with a ha
  have m : -a⁻¹ ≤ -a := neg_le_neg (ha.2.le.trans ((one_le_inv₀ ha.1).mpr ha.2.le))
  have r : J a ⊆ Iio 0 := fun _ ht => ht.2.trans_lt (neg_lt_zero.mpr ha.1)
  have z : ContinuousOn (fun x => W (-x)) (Ioi 0) :=
    hw.comp continuous_neg.continuousOn fun _ hx => neg_lt_zero.mpr hx
  rw [integral_indicator (show MeasurableSet (J a) from measurableSet_Ioc),
    Measure.restrict_restrict (show MeasurableSet (J a) from measurableSet_Ioc),
    inter_eq_self_of_subset_left r,← intervalIntegral.integral_of_le m,
    SK.observation,InIn.average_ext e a ha.1 ha.2 (G := fun t => ∫ x in a..t, W (-x))
    (by intro t ht; rw [SK.sampleAt,dite_eq_left ⟨ha.1,ht⟩,intervalIntegral.integral_comp_neg]),
    InIn.average_integral e a _ ha.1 ha.2 z,← intervalIntegral.integral_comp_neg]
  simp only [F,neg_neg]

include h hp ha hv in
lemma density_cont (k : inputs K r y z) : Bulk.Reg (density p (f 0) K v) := by
  have l (a : Bool) : Bulk.Reg (externalWeight p r y z a) := by
    have c : Bulk.Reg (Bulk.power (ix p.l)) :=
      fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul c).mul
      (((Dyson.leg r a).cf.mul (Dyson.leg y a).cf).mul (Dyson.leg z a).cf)
  have b : Bulk.Reg (wave p v) :=
    continuousOn_const.mul fun x hx => (power_deriv (Δ v) x hx).continuousAt.continuousWithinAt
  refine ((Triad.metric 4).mul (((l false).mul b).add ((l true).mul b))).congr ?_
  intro x hx
  have d (a : Bool) :
      ((p.Λ:ℂ)^3/p.α) * directTerm p (f 0) K v a x = externalWeight p r y z a x * wave p v x := by
    rw [← place_weight ha k a hx,mul_assoc]
    exact congrArg (_ * ·) (readD h hp ha hv K ![a] ![x] hx).limUnder_eq
  rw [density,mul_assoc _ ((p.Λ:ℂ)^3/p.α),mul_add ((p.Λ:ℂ)^3/p.α),d,d]
  rfl

def coefficient (p : Model) (B : ℂ) (K : Mom) (v e : ℝ) : ℂ :=
  ∫ t in Iio (0:ℝ), InIn.damping e (-t) * density p B K v t

def measured (p : Model) (B : ℂ) (X : ℝ → Mom) (e : ℝ) : Wave :=
  fun q => ∫ t in Iio (0:ℝ), regulated p B (X q) e q t

variable (he : 0 < e)
include h hp ha hv he

theorem placed (k : inputs K r y z) :
    Tendsto (SK.observation (placedD p (f 0) K v r y z) e) pos0
      (𝓝 (SK.Triangle.norm r y z * coefficient p (f 0) K v e)) := by
  have z₀ (a : Bool) := (directB (r := r) (y := y) (z := z) hp ha hv a he).2.1 v
  have w : IntegrableOn (fun t => InIn.damping e (-t) * density p (f 0) K v t) (Iio 0) := by
    apply ((z₀ false).add (z₀ true)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact (density_eq h hp ha hv k hx).symm
  let N := SK.Triangle.norm r y z
  have a := from_window (e := e) (W := fun t => N * density p (f 0) K v t)
      (continuousOn_const.mul (density_cont h hp ha hv k))
      (by simpa only [IntegrableOn,mul_left_comm N] using! w.const_mul N)
  simp only [intervalIntegral.integral_const_mul,mul_left_comm (InIn.damping _ _) N,
    integral_const_mul N] at a
  exact a

theorem compare (k : inputs K r y z) (X : ℝ → Mom)
    (hX : ∀ᶠ q in pos0, inputs (X q) r y z) :
    (∀ᶠ q in pos0, IntegrableOn (regulated p (f 0) (X q) e q) (Iio 0)) ∧
    Tendsto (sample v (measured p (f 0) X e)) pos0
      (𝓝 (coefficient p (f 0) K v e)) := by
  have z₀ (a : Bool) := directB (r := r) (y := y) (z := z) hp ha hv a he
  let T := fun (a : Bool) (q : ℝ) => ∫ t in Iio (0:ℝ), three p a r y z e t * centered p a t q
  have b : ∀ᶠ q in pos0, IntegrableOn (regulated p (f 0) (X q) e q) (Iio 0) ∧
      measured p (f 0) X e q = T false q + T true q := by
    filter_upwards [hX,self_mem_nhdsWithin] with q j hq
    have w := ((z₀ false).1 q hq).add ((z₀ true).1 q hq)
    have a : regulated p (f 0) (X q) e q =ᵐ[volume.restrict (Iio 0)]
        fun t => three p false r y z e t * centered p false t q + three p true r y z e t * centered p true t q := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      exact regulated_eq h hp ha (e := e) j ht hq
    refine ⟨w.congr a.symm,?_⟩
    rw [measured,integral_congr_ae a,integral_add ((z₀ false).1 q hq) ((z₀ true).1 q hq)]
  have d := (z₀ false).2.2.add (z₀ true).2.2
  have c : coefficient p (f 0) K v e =
      (∫ t in Iio (0:ℝ), three p false r y z e t * wave p v t) +
      (∫ t in Iio (0:ℝ), three p true r y z e t * wave p v t) := by
    rw [coefficient]
    trans ∫ t in Iio (0:ℝ), three p false r y z e t * wave p v t +
      three p true r y z e t * wave p v t
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      exact density_eq h hp ha hv k ht
    rw [integral_add ((z₀ false).2.1 v) ((z₀ true).2.1 v)]
  refine ⟨b.mono fun _ u => u.1,?_⟩
  rw [c]
  apply d.congr'
  filter_upwards [b,(Spectrum.shrink (show 0 < dilation v from Real.exp_pos _)).eventually b]
    with q c i
  simp only [Triad.sample,c.2,i.2,T]
  ring

/- Once the soft coefficient has been read at positive damping, its Abel
boundary value is the coefficient of the direct term of Appendix B. -/
omit he in
theorem abel (k : Triplet K r y z) (hs : r+y+z=1) :
    Tendsto (fun e => SK.Triangle.norm r y z * coefficient p (f 0) (cycle (cycle K)) v e)
      pos0 (𝓝 (Triad.factor p v * Q (p.l+v) r y z)) := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  let D := BD.Schlafli.vacuum k.R.pr n
  have t : SK.Reads (placedD p (f 0) (cycle (cycle K)) v r y z)
      (Triad.factor p v * Q (p.l+v) r y z) := by
    apply SK.reads_window ((SK.read_Q p.l y z D.kernel (by linarith) k.R.pt.ne'
      k.R.pu.ne' k.R.pr.ne').scale _)
    intro c hc
    rw [Attach.direct_eq h hp ha hv k,Attach.integrated h hp ha hv k.R.pr k.R.pt k.R.pu D hc]
    rfl
  obtain ⟨_,j,a,b⟩ := t
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact tendsto_nhds_unique (a e he) (placed h hp ha hv he (on_cycle k))

end MWZ.ExchangeDirect
