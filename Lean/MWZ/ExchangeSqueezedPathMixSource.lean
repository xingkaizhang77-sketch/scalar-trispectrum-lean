module
public import MWZ.ExchangeSqueezedPathMixW

/-! Pass from the regulated SK reading to the damped integral of the
Green source. The second derivative coupling has no constant term
at the origin. In the undifferentiated term the constant is common
to both branches and cancels before the late endpoint is removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeArm MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded

variable {p : Model} {R v e : ℝ}

lemma lift_int {F : Wave} (h : IntegrableOn (fun t => F t * Bulk.power (3/2) t) (Iio 0))
    (v : ℝ) : IntegrableOn (fun t => F t * Bulk.power (Δ v) t) (Iio 0) := by
  have z : Integrable (fun t => (F t * Bulk.power (3/2) t) * Bulk.power (ix v) t)
      (volume.restrict (Iio 0)) := by
    apply h.norm.mono'
    · exact h.aestronglyMeasurable.mul ((regPow _).aestronglyMeasurable measurableSet_Iio)
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [norm_mul _ (Bulk.power _ _),Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos
      (neg_pos.mpr ht)]
    simp [ix]
  apply z.congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  rw [mul_assoc,Bulk.power,Bulk.power,Bulk.power,Δ,
    cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]

lemma bare_int (p : Model) (R v : ℝ) (he : 0<e) :
    IntegrableOn (fun t => InIn.damping e (-t) * (ExchangeArm.test p R v false t -
      ExchangeArm.test p R v true t)) (Iio 0) := by
  have z (a : Bool) :=
    let l : linearGrowth (Dyson.leg R a).f := leg_growth _ _ (Dyson.branch_sq a)
    let q := (ExchangeDirect.jet a R).prod (ExchangeDirect.jet a R)
    lift_int (ExchangeDirect.envelope p.l (U:=(Dyson.leg R a).f) (V:=(Dyson.leg R a).f)
      (T := fun _ => 1) (N := extNorm R * extNorm R)
      (by simpa only [mul_one,Pi.mul_apply] using q.value) he l l unit_growth) v
  apply ((z false).sub (z true)).congr
  refine .of_forall fun t => ?_
  simp only [Pi.sub_apply,ExchangeArm.test,ExchangeDirect.subtracted]
  ring

lemma slope_int (p : Model) (R v : ℝ) (a : Bool) (he : 0<e) :
    IntegrableOn (fun t => InIn.damping e (-t) * insertionW p R v a t) (Iio 0) := by
  have hk : (ExchangeGradient.freqH a R R).re=0 := by
    cases a <;> simp [ExchangeGradient.freqH,ExchangeLate.grad,Dyson.branchSign]
  have z (n : ℕ) (hn : 2≤n) := lift_int (ExchangeGradient.integrable p hn hk he) v
  apply (((z 2 le_rfl).add ((z 3 (by decide)).const_mul (ExchangeLate.grad a R))).const_mul
    (-2 * (R:ℂ)^2 * (extNorm R)^2)).congr
  refine .of_forall fun t => ?_
  simp only [insertionW,ExchangeGradient.test,ExchangeGradient.freqH,Pi.add_apply,dp,vel,InIn.dprod,
    ExchangeLate.grad,Dyson.leg,Bulk.external,Bulk.light,plane,neg_add,add_mul,neg_mul,exp_add]
  ring

lemma W_integrable (p : Model) (R v : ℝ) (he : 0<e) :
    IntegrableOn (fun t => InIn.damping e (-t) * W p R v t) (Iio 0) := by
  apply (((bare_int p R v he).const_mul I).add
    (((slope_int p R v false he).sub (slope_int p R v true he)).const_mul
      (Attach.d p * p.l * Attach.bg p))).congr
  refine .of_forall fun t => ?_
  simp only [W_split,Pi.add_apply,Pi.sub_apply]
  ring

theorem w_read (hR : 0<R) (hv : v^2=p.m^2) :
    (∀ e : ℝ, 0<e → IntegrableOn (fun t => InIn.damping e (-t) * W p R v t) (Iio (0:ℝ))) ∧
    Tendsto (fun e => 2 * Bulk.cubic (Attach.d p) p.l * Triad.factor p v / (-2 * Δ v) *
      ∫ t in Iio (0:ℝ), InIn.damping e (-t) * W p R v t) pos0 (𝓝 (mixValue p R v)) := by
  obtain ⟨_,_,j,b⟩ := W_eval hR hv
  refine ⟨fun _ he => W_integrable p R v he,?_⟩
  rw [← raw_eq_mix]
  apply Filter.Tendsto.const_mul
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact tendsto_nhds_unique (j e he) (ExchangeDirect.from_window
    (W_reg p R v) (W_integrable p R v he))

end MWZ.ExchangeSqueezed
