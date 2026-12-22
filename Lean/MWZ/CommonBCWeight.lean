module
public import MWZ.CommonBCExact
/-! A bounded current with at most polynomial growth on the real
past axis is integrable against a massive leg at fixed positive switch. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC (Admits)
open MWZ.ExchangeLate (regPow late area)
variable {e r : ℝ} {U W : Wave}

def Good (W : Wave) := IntegrableOn (fun t => W t * Bulk.power (3/2) t) (Iio 0)

lemma Good.scale (h : Good W) (C : ℂ) : Good (fun t => C*W t) := by
  unfold Good at *
  simpa only [mul_assoc] using! h.const_mul C

lemma Good.add (h : Good W) (u : Good U) : Good (fun t => W t + U t) := by
  unfold Good at *
  simpa only [Pi.add_apply,add_mul] using! h.add u

lemma Good.contour (p : Model) (a : Bool) (hk : 0<k) (h : Good W) :
    IntegrableOn (fun x => W x * rightMode p a k x) (Iio 0) := by
  obtain ⟨C,c,l⟩ := field_bound p
  apply (h.norm.const_mul C).mono'
  · have j := (field_reg p a hk).2
    have n := (regPow (3/2)).aestronglyMeasurable (μ:=volume) measurableSet_Iio
    apply (((h.aestronglyMeasurable.aemeasurable.div n.aemeasurable).aestronglyMeasurable).mul
      (j.aestronglyMeasurable measurableSet_Iio)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have nz : Bulk.power (3/2) x ≠ 0 :=
      cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'))
    simp only [Pi.mul_apply,Pi.div_apply,mul_div_cancel_right₀ _ nz]
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [norm_mul,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx),
    show (3/2:ℂ).re=3/2 by norm_num,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (l a _ hk x hx).2 (norm_nonneg _)

def outer (U : Wave) (e t : ℝ) := damping e (-t) * U t / (t:ℂ)^2

structure Regular (a : Bool) (U : Wave) : Prop where
  lift : ∃ r, Admits a r U
  localBound : ∃ B : ℝ, ∀ x∈ExchangeLate.late, ‖U x‖ ≤ B

lemma regular_growth (h : Admits a r U) : ∃ N C, ExchangeAbel.Growth U N C := by
  obtain ⟨θ,C,N,u,_,_,j⟩ := h.lift.grade.bound 1 one_pos
  refine ⟨N,Real.exp C,h.lift.reg,(Real.exp_pos _).le,fun x hx => ?_⟩
  have p : 1 ≤ -x := by linarith
  have z := j (Real.log (-x)) (Real.log_nonneg p) 0 ⟨le_rfl,u.le⟩
  rw [BDOrderBC.pt_zero,← show LogPlane.edge x = ↑(Real.log (-x)) from rfl,
    h.lift.real x (by linarith),mul_zero,add_zero,Real.exp_add,mul_comm N,
    ←Real.rpow_def_of_pos (show 0< -x by linarith)] at z
  exact z

lemma Regular.good (h : Regular a U) (he : 0<e) : Good (outer U e) := by
  obtain ⟨r,g⟩ := h.lift
  obtain ⟨N,C,t⟩ := regular_growth g
  rw [Good,show Iio (0:ℝ) = Iic (-1) ∪ late by
    ext x
    exact ⟨fun l => (le_or_gt x (-1)).imp_right fun d => ⟨d,l⟩,fun
      | .inl hx => (mem_Iic.mp hx).trans_lt neg_one_lt_zero
      | .inr hx => hx.2⟩,integrableOn_union]
  constructor
  · have i := t.integrable 2 (3/2) (show 0<(e:ℂ).re from he)
    have j := t.integrable 3 (3/2) (show 0<(e:ℂ).re from he)
    apply (i.sub (j.const_mul (e:ℂ))).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have n := ofReal_ne_zero.mpr (ExchangeAbel.neg hx).ne
    simp only [ExchangeAbel.entry,ExchangeAbel.pw,Pi.sub_apply,outer,damping,ofReal_neg,
      mul_neg,neg_mul,neg_neg]
    field_simp
    ring
  obtain ⟨B,b⟩ := h.localBound
  have v := ExchangeCarrier.finalTime (X:=fun _ => U) (fun _ => t.cont) (fun _ => b)
    (fun _ _ => tendsto_const_nhds)
  obtain ⟨D,d⟩ := v.envelope 0 e he.le
  apply (area.const_mul D).mono'
  · exact (((v.regular 0 e).mul (regPow _)).mono Ioo_subset_Iio_self).aestronglyMeasurable
      measurableSet_Ioo
  exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => d x hx)

lemma Regular.scale (h : Regular a U) (C : ℂ) : Regular a (fun x => C*U x) := by
  obtain ⟨_,g⟩ := h.lift
  obtain ⟨B,b⟩ := h.localBound
  exact ⟨⟨_,g.scale C⟩,‖C‖*B,fun t ht => norm_mul_le_of_le le_rfl (b t ht)⟩

lemma Regular.mul (h : Regular a U) (j : Regular a W) : Regular a (fun x => U x * W x) := by
  obtain ⟨_,g⟩ := h.lift
  obtain ⟨_,k⟩ := j.lift
  obtain ⟨B,b⟩ := h.localBound
  obtain ⟨D,d⟩ := j.localBound
  exact ⟨⟨_,g.mul k⟩,B*D,fun t ht => norm_mul_le_of_le (b t ht) (d t ht)⟩

lemma Regular.add (h : Regular a U) (j : Regular a W) : Regular a (fun x => U x + W x) := by
  obtain ⟨r,g⟩ := h.lift
  obtain ⟨s,k⟩ := j.lift
  obtain ⟨B,b⟩ := h.localBound
  obtain ⟨D,d⟩ := j.localBound
  exact ⟨⟨_,(g.mono (le_max_left r s)).add (k.mono (le_max_right _ _))⟩,B+D,
    fun t ht => (norm_add_le _ _).trans (add_le_add (b t ht) (d t ht))⟩

lemma regular_leg (a : Bool) (hr : 0<r) :
    Regular a (fun t : ℝ => exp (ExchangeCarrier.speed a*r*t)) := by
  refine ⟨⟨_,BDOrderBC.exponential a hr⟩,1,fun t _ => ?_⟩
  rw [mul_assoc,← ofReal_mul,ExchangeCarrier.speed_im]

lemma regular_mode (p : Model) (a : Bool) (hk : 0<k) :
    Regular a (rightMode p a k) := by
  obtain ⟨M,m,v⟩ := field_bound p
  refine ⟨⟨0,_,BDOrderBC.small_mode p a hk⟩,M,fun t ht => ?_⟩
  exact (v a _ hk t ht.2).2.trans (mul_le_of_le_one_right m (Real.rpow_le_one
    (neg_pos.mpr ht.2).le (by linarith [ht.1]) (by norm_num)))

end MWZ.CommonBC
