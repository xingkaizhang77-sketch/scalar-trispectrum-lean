module
public import MWZ.ExchangeChargedLateBounds

/-! Convergence of the branch difference and of both compact primitives
for hard momenta tending to a positive triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum
variable (p : Model) (a : Bool) {r t u d D x : ℝ}

lemma field_reg (hr : 0<r) : Bulk.Reg (leftMode p a r) ∧ Bulk.Reg (rightMode p a r) := by
  have k : Bulk.Reg (BD.Schlafli.mode r p.m) :=
    fun _ hx => ((BD.Schlafli.free hr (Action.mu_pos p.principal).ne').d _ hx).continuousAt.continuousWithinAt
  have g : Bulk.Reg (fun t => I*conj (BD.Schlafli.mode r p.m t)) :=
    continuousOn_const.mul k.star
  cases a
  · exact ⟨g.neg,k⟩
  · exact ⟨k,g⟩

lemma src_reg : Bulk.Reg (Attach.sourceB p r t u a) := by
  have h : Bulk.Reg (Bulk.power (ix p.l)) :=
    fun _ hx => (power_deriv _ _ hx).continuousAt.continuousWithinAt
  have f (r : ℝ) := (Dyson.leg r a).cf
  have g (r : ℝ) := (Dyson.leg r a).cv
  exact h.mul (((f t).mul (f u)).neg.add (continuousOn_const.mul
    ((continuous_ofReal.pow 2).continuousOn.neg.mul
    (((g t).mul (g u)).add ((continuousOn_const.mul (f t)).mul (f u))))))

lemma factor_reg {F G : Wave} (hf : Bulk.Reg F) (hg : Bulk.Reg G) : Bulk.Reg (density F G) :=
  (hf.mul hg).div (Complex.continuous_ofReal.pow 4).continuousOn
    fun _ hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)

lemma diff_reg (hr : 0<r) : Bulk.Reg (difference p a r t u) :=
  factor_reg (field_reg p a hr).1 ((src_reg p a).sub (src_reg p (!a)))

lemma body_reg (i j : Bool) (hr : 0<r) : Bulk.Reg (body p a i j r t u) := by
  apply factor_reg _ (src_reg p j)
  split
  · exact (field_reg p a hr).1
  · exact (field_reg p a hr).2

lemma root_int (x : ℝ) : IntervalIntegrable (fun y : ℝ => (-y)^(-1/2:ℝ)) volume x 0 := by
  simpa only [zero_sub,neg_neg,neg_zero] using
    (intervalIntegral.intervalIntegrable_rpow' (a := -x) (b := 0)
      (by norm_num : -1 < (-1/2:ℝ))).comp_sub_left 0

lemma gap_int (hr : 0<r) (ht : 0<t) (hu : 0<u) (hx : x<0) :
    IntegrableOn (difference p a r t u) (Ioc x 0) := by
  obtain ⟨S,_,e⟩ := density_bounds p (lt_min hr (lt_min ht hu))
    (hr.trans_le (le_max_left r (max t u))) (neg_pos.mpr hx)
  have b : IntegrableOn (fun y : ℝ => S * (-y)^(-1/2:ℝ)) (Ioo x 0) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp ((root_int x).const_mul _)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  apply b.mono' ((diff_reg p a hr).mono Ioo_subset_Iio_self |>.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  exact (e (r:=r) (t:=t) (u:=u) (by simp) (by simp) (by simp) y
    ⟨by simpa using hy.1.le,hy.2⟩ a).1

variable {H T U : ℝ → ℝ} (hd : 0<d) (hr : Range H d D) (ht : Range T d D) (hu : Range U d D)

include hd hr
lemma field_tends (hx : x<0) :
    Tendsto (fun q => leftMode p a (H q) x) pos0 (𝓝 (leftMode p a (H 0) x)) ∧
    Tendsto (fun q => rightMode p a (H q) x) pos0 (𝓝 (rightMode p a (H 0) x)) := by
  have h : Tendsto (fun q => BD.Schlafli.mode (H q) p.m x) pos0
      (𝓝 (BD.Schlafli.mode (H 0) p.m x)) :=
    (Attach.mode_cont (Action.mu_pos p.principal).ne' (hd.trans_le (hr.1 _).1) hx).tendsto.comp hr.2
  cases a
  · exact ⟨(h.star.const_mul I).neg,h⟩
  · exact ⟨h,h.star.const_mul I⟩

include ht hu
lemma src_tends (x : ℝ) : Tendsto (fun q => Attach.sourceB p (H q) (T q) (U q) a x)
    pos0 (𝓝 (Attach.sourceB p (H 0) (T 0) (U 0) a x)) := by
  have l {Y : ℝ → ℝ} (hy : Range Y d D) :
      Tendsto (fun q => (Dyson.leg (Y q) a).f x) pos0 (𝓝 ((Dyson.leg (Y 0) a).f x)) ∧
      Tendsto (fun q => (Dyson.leg (Y q) a).v x) pos0 (𝓝 ((Dyson.leg (Y 0) a).v x)) := by
    have h := (hd.trans_le (hy.1 0).1).ne'
    have f : ContinuousAt (fun k => (Dyson.leg k a).f x) (Y 0) := by
      simp only [Dyson.leg,Bulk.external,Bulk.light,plane,extNorm]
      fun_prop (disch := simp [h])
    have g : ContinuousAt (fun k => (Dyson.leg k a).v x) (Y 0) := by
      simp only [Dyson.leg,Bulk.external,Bulk.light,plane,extNorm]
      fun_prop (disch := simp [h])
    exact ⟨f.tendsto.comp hy.2,g.tendsto.comp hy.2⟩
  have dot := (((hr.2.ofReal.pow 2).sub (ht.2.ofReal.pow 2)).sub (hu.2.ofReal.pow 2)).div_const (2:ℂ)
  have z := ((l ht).2.mul (l hu).2).add ((dot.mul (l ht).1).mul (l hu).1)
  exact ((((l ht).1.mul (l hu).1).neg.add ((z.const_mul (-(x:ℂ)^2)).const_mul
    (2 * Attach.d p * Attach.bg p))).const_mul (Bulk.power (ix p.l) x))

lemma gap_tends (hx : x<0) : Tendsto (fun q => gap p a (H q) (T q) (U q) x)
    pos0 (𝓝 (gap p a (H 0) (T 0) (U 0) x)) := by
  obtain ⟨S,_,b⟩ := density_bounds p hd (hd.trans_le ((hr.1 0).1.trans (hr.1 0).2)) (neg_pos.mpr hx)
  simp only [gap,integral_Ioc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => S * (-y)^(-1/2:ℝ))
  · exact .of_forall fun q => ((diff_reg p a (hd.trans_le (hr.1 q).1)).mono
      Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  · refine .of_forall fun q => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (b (hr.1 q) (ht.1 q) (hu.1 q) y ⟨by simpa using hy.1.le,hy.2⟩ a).1
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp ((root_int x).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact ((field_tends p a hd hr hy.2).1.mul
      ((src_tends p a hd hr ht hu y).sub (src_tends p (!a) hd hr ht hu y))).div_const _

lemma body_tends (i j : Bool) (hx : x<0) :
    Tendsto (fun q => ∫ y in (-1:ℝ)..x, body p a i j (H q) (T q) (U q) y) pos0
      (𝓝 (∫ y in (-1:ℝ)..x, body p a i j (H 0) (T 0) (U 0) y)) := by
  let L := max 1 (-x)
  have h : 0<L := one_pos.trans_le (le_max_left _ _)
  obtain ⟨S,_,b⟩ := density_bounds p hd (hd.trans_le ((hr.1 0).1.trans (hr.1 0).2)) h
  have k : uIcc (-1) x ⊆ Iio 0 := negInterval neg_one_lt_zero hx
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y => S * (-y)^(-5/2:ℝ))
  · exact .of_forall fun q => ((body_reg p a i j (hd.trans_le (hr.1 q).1)).mono
      (uIoc_subset_uIcc.trans k)).aestronglyMeasurable measurableSet_uIoc
  · refine .of_forall fun q => .of_forall fun y hy => ?_
    have u := uIoc_subset_uIcc hy
    have l : -L ≤ y := by
      unfold L
      exact le_trans (le_min (neg_le_neg (le_max_left _ _)) (by linarith [le_max_right (1:ℝ) (-x)])) u.1
    exact (b (hr.1 q) (ht.1 q) (hu.1 q) y ⟨l,k u⟩ a).2 i j
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuous_neg.continuousOn.rpow_const
      fun y hy => .inl (neg_ne_zero.mpr (mem_Iio.mp (k hy)).ne))
  · refine .of_forall fun y hy => ?_
    have z := field_tends p a hd hr (k (uIoc_subset_uIcc hy))
    have v := src_tends p j hd hr ht hu y
    cases i
    · exact (z.2.mul v).div_const _
    · exact (z.1.mul v).div_const _

lemma late_tends (hx : x<0) : Tendsto (fun q => late p a (H q) (T q) (U q) x)
    pos0 (𝓝 (late p a (H 0) (T 0) (U 0) x)) :=
  ((field_tends p a hd hr hx).1.mul (body_tends p a hd hr ht hu false a hx)).add
    ((field_tends p a hd hr hx).2.mul ((gap_tends p a hd hr ht hu hx).sub
      (body_tends p a hd hr ht hu true (!a) hx)))

end MWZ.ExchangeCharged
