module
public import MWZ.OrdersWindowFar
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Spectrum (pos0)
open MWZ.Window MWZ.External

open MWZ.ExchangeSurface
variable {u du : Wave} {z w : ℂ} {r m s C : ℝ}

lemma out_eq (u : Wave) (z w : ℂ) (e t : ℝ) (ht : t<0) :
    damping e (-t) * out z w u t =
      ExchangeAbel.entry 7 (z-4) (edge w e) u t -
      e * ExchangeAbel.entry 8 (z-4) (edge w e) u t := by
  have h := ofReal_ne_zero.mpr ht.ne
  simp only [ExchangeAbel.entry,ExchangeAbel.pw,edge,add_mul,exp_add,
    out,ExchangeSurface.wave,ExchangeSurface.mode,Bulk.power,cpow_sub _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),
    cpow_ofNat]
  simp only [ofReal_neg,damping,neg_mul,mul_neg,neg_neg]
  field_simp;ring

lemma damped (hz : 1/2≤z.re) (hx : z.re ≤ 5/2) (hw : w.re=0)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) (hs : s^2=1)
    (hn : w+freq r s≠0) (hn' : w-freq r s≠0) :
    ∃ X, Stable (fun c => ∫ x in c.a..c.b, out z w u x) X := by
  have h : (r:ℂ)^2+w^2 ≠ 0 := by
    have k : (s:ℂ)^2=1 := by exact_mod_cast hs
    rw [show (r:ℂ)^2+w^2 = (w+freq r s)*(w-freq r s) by
      rw [←sq_sub_sq,freq,mul_pow,k,mul_one,mul_pow,neg_sq,I_sq];ring]
    exact mul_ne_zero hn hn'
  obtain ⟨K,g⟩ := growth hu bd hm
  have j : (z-4).re ≤ -3/2 := by norm_num;linarith
  obtain ⟨X,x⟩ := convergent hu g j hw h 7
  obtain ⟨Y,y⟩ := convergent hu g j hw h 8
  let f (e t : ℝ) := damping e (-t) * out z w u t
  have c := out_cont hz hw hu bd hm
  have cf (e : ℝ) : ContinuousOn (f e) (Iic 0) :=
    (show Continuous (fun t => damping e (-t)) by unfold damping;fun_prop).continuousOn.mul c
  have a : Harmonic (out z w u) := by
    intro e he
    have b := (g.integrable 7 (z-4) (shifted hw he)).sub
      ((g.integrable 8 (z-4) (shifted hw he)).const_mul (e:ℂ))
    have k : IntegrableOn (f e) (Iic (-1)) := b.congr
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht => (out_eq u z w e t (ExchangeAbel.neg ht)).symm)
    apply (k.union (((cf e).mono (Icc_subset_Iic_self (a:=-1))).integrableOn_Icc)).mono_set
    intro t ht
    rcases le_total t (-1) with s|s
    · exact Or.inl s
    exact Or.inr ⟨s,(mem_Iio.mp ht).le⟩
  have d : Continuous (fun e : ℝ => ∫ t in (-1:ℝ)..0, damping e (-t) * out z w u (min t 0)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    apply Continuous.mul
    · unfold damping;fun_prop
    exact c.comp_continuous (by fun_prop) fun _ => min_le_right _ _
  have l : Tendsto (fun e => ∫ t in Ioc (-1:ℝ) 0, f e t) pos0
      (𝓝 (∫ t in (-1:ℝ)..0, damping 0 (-t) * out z w u (min t 0))) := by
    apply ((d.tendsto 0).mono_left nhdsWithin_le_nhds).congr
    intro e
    rw [intervalIntegral.integral_of_le neg_one_lt_zero.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [min_eq_left ht.2,f]
  have ie : Tendsto (fun e : ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have t := (x.sub (ie.mul y)).add l
  refine ⟨_,strong (c.mono Iio_subset_Iic_self) a
    (ExchangeSurface.ordinary (c.mono Iio_subset_Iic_self) a (t.congr' ?_))⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [←ExchangeLate.glue (a e he)]
  congr 1
  have v := shifted hw (mem_Ioi.mp he)
  rw [ExchangeAbel.moment,ExchangeAbel.moment,←integral_const_mul,
    ←integral_sub (g.integrable 7 (z-4) v) ((g.integrable 8 (z-4) v).const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
    (out_eq u z w e t (ExchangeAbel.neg ht)).symm

end MWZ.Orders.Windowed
