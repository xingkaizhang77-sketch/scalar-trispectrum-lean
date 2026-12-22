module
public import MWZ.CommonOuterPrim
/-! Before the soft limit the summed direct integral can differ by
a finite endpoint contribution. It must be kept through the late finite part. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

lemma decay (s : ℂ) (h : s.re = 3/2) :
    Tendsto (Bulk.power s) future (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t : Tendsto (fun b : ℝ => (-b)^(3/2:ℝ)) future (𝓝 0) := by
    have m : Continuous (fun b : ℝ => (-b)^(3/2:ℝ)) := by fun_prop (disch := norm_num)
    simpa using (m.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Iio 0))
  apply t.congr'
  filter_upwards [Orders.negTop] with b hb
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hb),h]

lemma vanish_tail (p : Model) (a : Bool) (hk : 0 < k) :
    Tendsto (fun b => CommonBC.tail p k a b) future (𝓝 0) := by
  have h := (tail_expansion p hk a).mul (decay (3/2) (by norm_num))
  have w : Tendsto (mainTail p k a) future (𝓝 0) := by
    have t (u : Bool) := (decay _ (z_re p u)).const_mul
      (-((if a then 1 else I)*Split.amp k p.m a u*CommonBC.C p/CommonBC.z p u))
    unfold mainTail
    simpa only [Fintype.sum_bool,mul_zero,add_zero] using (t true).add (t false)
  rw [zero_mul] at h
  have m := h.add w
  rw [add_zero] at m
  apply m.congr'
  filter_upwards [Orders.negTop] with b hb
  have n : (↑(-b):ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr hb).ne'))
  rw [Bulk.power,div_mul_cancel₀ _ n,sub_add_cancel]

lemma bounded_primitive (p : Model) (k : ℝ) (a : Bool) (N : ℂ) :
    Bulk.bounded (fun b => mainOuter p k a N b * Bulk.power (3/2) b) := by
  apply IsBigO.of_bound (‖coef p k a N true‖+‖coef p k a N false‖)
  filter_upwards [Orders.negTop] with b hb
  have w (u : Bool) :
      ‖coef p k a N u * Bulk.power (-CommonBC.z p (!u)) b * Bulk.power (3/2) b‖ =
        ‖coef p k a N u‖ := by
    rw [mul_assoc,Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr hb).ne'),
      norm_mul,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hb)]
    norm_num [z_re]
  simp only [mainOuter,Fintype.sum_bool,add_mul,norm_one,mul_one]
  exact (norm_add_le _ _).trans (by rw [w,w])

lemma small {L : Wave} (h : Good p a k e L N) (hk : 0<k) :
    Tendsto (fun b => (∫ t in Iic b, outer p a k e L t) * CommonBC.tail p k a b -
        mainOuter p k a N b * mainTail p k a b) future (𝓝 0) := by
  obtain ⟨_,v⟩ := convergence h hk
  have i := v.mul (vanish_tail p a hk)
  have j := (tail_expansion p hk a).zero_mul_isBoundedUnder_le
    ((isBigO_one_iff ℝ).mp (bounded_primitive p k a N))
  rw [mul_zero] at i
  have m := i.add j
  rw [add_zero] at m
  apply m.congr'
  filter_upwards [Orders.negTop] with b hb
  have n : (↑(-b):ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr hb).ne'))
  rw [Bulk.power,mul_comm (mainOuter _ _ _ _ b) (_ ^ _), ← mul_assoc (_ / _),div_mul_cancel₀ _ n]
  ring

def adjust (p : Model) (k : ℝ) (N : ℂ) := N * residueOuter p / softScale p k
def missing (p : Model) (k e : ℝ) (L : Bool → Wave) (b : ℝ) :=
  (∑ a : Bool, (∫ t in Iic b, outer p a k e (L a) t) * CommonBC.tail p k a b) / softScale p k

theorem limit {L : Bool → Wave} (h : ∀ a, Good p a k e (L a) N) (hk : 0<k) :
    Tendsto (missing p k e L) future (𝓝 (adjust p k N)) := by
  have m := ((small (h true) hk).add (small (h false) hk)).add_const (N * residueOuter p)
  rw [add_zero,zero_add] at m
  apply (m.div_const (softScale p k)).congr'
  filter_upwards [Orders.negTop] with b hb
  rw [← product p k N hb]
  simp only [missing,Fintype.sum_bool]
  ring

lemma adjust_zero (p : Model) {n : Wave} (h : Tendsto n pos0 (𝓝 N)) :
    Tendsto (fun k => adjust p k (n k)) pos0 (𝓝 0) := by
  have u : Tendsto (fun k => (softScale p k)⁻¹) pos0 (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have c : Continuous (fun x : ℝ => x^(3/2:ℝ)) := by fun_prop (disch := norm_num)
    have t : Tendsto (fun x : ℝ => x^(3/2:ℝ)) pos0 (𝓝 0) := by
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_inv,softScale,norm_cpow_eq_rpow_re_of_pos hx]
    norm_num [ix,Real.rpow_neg (mem_Ioi.mp hx).le]
  simpa only [adjust,div_eq_mul_inv,mul_zero] using (h.mul_const (residueOuter p)).mul u

end MWZ.CommonOuter
