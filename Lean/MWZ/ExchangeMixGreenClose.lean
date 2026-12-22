module
public import MWZ.ExchangeMixGreenFuture
public import MWZ.ExchangeSqueezedPathMixSource

/-! The mixed hard pair in physical integration order, before removal
of the outer switch and at its Abel limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeCarrier
open MWZ.ExchangeLate (regPow)

variable {p : Model} {P : Bool → Wave} {R v e : ℝ}
  (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (hv : v^2=p.m^2)

include hp hR
lemma regular_pair (v : ℝ) : Reg (X p P R v) ∧ Reg (L p P R v) := by
  have s (a : Bool) : Reg (G p P R a) :=
    (continuousOn_const.mul (((hp.growth (!a)).1).comp (continuous_const.mul continuous_id).continuousOn
      (fun _ h => mul_neg_of_pos_of_neg hR h))).star
  have y (a : Bool) : Reg (Lone p P R v a) :=
    (((metric 3).mul (regPow _)).mul (Dyson.leg R a).cv).mul (s a)
  have z (a : Bool) : Reg (Xone p P R v a) :=
    (((regPow _).div (continuous_ofReal.pow _).continuousOn
      (fun _ h => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp h).ne))).mul
        (Dyson.leg R a).cf).mul (s a)
  exact ⟨(z true).sub (z false),(y true).sub (y false)⟩

lemma continuous_pair (v e : ℝ) :
    Reg (companion (Δ v) (X p P R v) (L p P R v) e) := by
  obtain ⟨u,y⟩ := regular_pair hp hR v
  have d : Continuous (D e) := by unfold D InIn.damping;fun_prop
  have f : Continuous (D' e) := by unfold D';fun_prop
  exact ((continuousOn_const.mul (d.continuousOn.mul u)).sub
    ((continuous_const.mul continuous_ofReal).continuousOn.mul (d.continuousOn.mul y))).add
    (((continuous_const.mul continuous_ofReal).mul f).continuousOn.mul u)

lemma future_pair (v e : ℝ) :
    Tendsto (fun t => D e t * X p P R v t) future (𝓝 0) ∧
    Tendsto (companion (Δ v) (X p P R v) (L p P R v) e) future (𝓝 0) := by
  have d := (show Continuous (D e) by unfold D InIn.damping;fun_prop).continuousWithinAt
    (s:=Iio (0:ℝ)) (x:=0)
  have f := (show Continuous (D' e) by unfold D';fun_prop).continuousWithinAt
    (s:=Iio (0:ℝ)) (x:=0)
  have x := X_zero hp hR v
  have l := L_zero hp hR v
  have r := d.tendsto.mul x
  rw [mul_zero] at r
  refine ⟨r,?_⟩
  have h := ((r.const_mul (2*Δ v-3)).sub ((d.tendsto.mul l).const_mul 2)).add
    (((axis.const_mul 2).mul f.tendsto).mul x)
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr
  intro t
  unfold companion times
  ring

include ha hv
theorem green_read (he : 0<e) :
    -2*Δ v*(∫ t in Iio (0:ℝ), D e t*L p P R v t) =
    (∫ t in Iio (0:ℝ), D e t*W p R v t) -
      ∫ t in Iio (0:ℝ), defect (Δ v) (X p P R v) (L p P R v) e t := by
  obtain ⟨A,g⟩ := sk_flux hp ha hR hv e
  have f := hard_test hp ha hR v
  obtain ⟨a,b⟩ := f.past (Δ v) he
  obtain ⟨l,m⟩ := future_pair hp hR v e
  have k := (f.integrable he).const_mul (-2*Δ v)
  have i := W_integrable p R v he
  have j := (f.vanish (Δ v)).int e he
  have r := weighted_zero (continuous_pair hp hR v e) (fun _ ht => (g _ ht).1)
    (fun _ ht => (g _ ht).2) a b l m ((k.sub i).add j)
  simp only [weighted] at r
  change IntegrableOn (fun t => D e t*W p R v t) (Iio 0) at i
  rw [integral_add (k.sub' i) j,integral_sub k i,integral_const_mul] at r
  linear_combination r

omit hp ha hR hv in
lemma fixed_pair (p : Model) (P : Bool → Wave) (R v e t : ℝ) :
    fixedU p P R false e t * Attach.wave p v t +
      fixedU p P R true e t * Attach.wave p v t =
      Bulk.cubic (Attach.d p) p.l * Triad.factor p v * (D e t * L p P R v t) := by
  simp only [fixedU,ExchangeCarrier.leg,normU,Attach.wave,sign,Bool.false_eq_true,ite_false,
    ite_true,D,L,Lone,lhs,Dyson.leg,Bulk.external,light,plane,phase_eq,speed,G,
    SoftRetarded.rescale,map_mul]
  by_cases ht : t=0
  · simp [ht]
  field_simp [ofReal_ne_zero.mpr ht]
  ring

omit hv in
theorem sum_eq (v : ℝ) (he : 0<e) :
    fixedSum p P R v e = 2 * Bulk.cubic (Attach.d p) p.l * Triad.factor p v *
      ∫ t in Iio (0:ℝ), D e t*L p P R v t := by
  have j (a : Bool) : IntegrableOn (fun t => fixedU p P R a e t * Attach.wave p v t) (Iio 0) :=
    ((ExchangeCarrier.actual hp ha a (r:=fun _ => R) (y:=fun _ => R)
      (N:=fun _ => normU p a R R) hR tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds).ref e he).2.1 v
  simp only [fixedSum,ExchangeCarrier.coefficient,origin,← integral_add (j false) (j true),fixed_pair,
    integral_const_mul]
  ring

theorem fixedLimit : Tendsto (fixedSum p P R v) pos0 (𝓝 (mixValue p R v)) := by
  let B := 2 * Bulk.cubic (Attach.d p) p.l * Triad.factor p v / (-2*Δ v)
  have d := (hard_test hp ha hR v).vanish (Δ v)
  have s := (w_read hR hv).2.sub (d.lim.const_mul B)
  rw [mul_zero,sub_zero] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [sum_eq hp ha hR v he]
  change B * (∫ t in Iio (0:ℝ), D e t*W p R v t) - B*_ = _
  rw [← mul_sub,← green_read hp ha hR hv he]
  unfold B
  have n : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  field_simp

end MWZ.ExchangeSqueezed
