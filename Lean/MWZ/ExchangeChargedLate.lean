module
public import MWZ.ExchangeChargedLatePass

/-! Late part of the charged Green solution. The two compact primitive
integrals grow at most like |x|^(-3/2). Their external fields supply
the compensating |x|^(3/2) uniformly on each hard band. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum

variable (p : Model) (a : Bool) {r t u d D x S : ℝ}

lemma regular_primitive {F : Wave} (f : Bulk.Reg F) :
    Bulk.Reg (fun x => ∫ y in (-1:ℝ)..x, F y) := by
  intro x hx
  exact (intervalIntegral.integral_hasDerivAt_right
    (f.mono (negInterval neg_one_lt_zero hx)).intervalIntegrable
    (f.stronglyMeasurableAtFilter isOpen_Iio x hx)
    (f.continuousAt (Iio_mem_nhds hx))).continuousAt.continuousWithinAt

lemma gap_reg (hr : 0<r) (ht : 0<t) (hu : 0<u) : Bulk.Reg (gap p a r t u) := by
  apply (continuousOn_const (c := gap p a r t u (-1)) |>.sub
    (regular_primitive (diff_reg p a (t:=t) (u:=u) hr))).congr
  intro x hx
  have d := (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)).mpr
    (gap_int p a hr ht hu neg_one_lt_zero)
  have h := (diff_reg p a (t:=t) (u:=u) hr).mono (negInterval neg_one_lt_zero hx)
  simp only [gap,Pi.sub_apply,← intervalIntegral.integral_of_le (mem_Iio.mp hx).le,
    ← intervalIntegral.integral_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)]
  exact (intervalIntegral.integral_interval_sub_left d h.intervalIntegrable).symm

theorem late_reg (hr : 0<r) (ht : 0<t) (hu : 0<u) : Bulk.Reg (late p a r t u) :=
  ((field_reg p a hr).1.mul (regular_primitive (body_reg p a false a (t:=t) (u:=u) hr))).add
    ((field_reg p a hr).2.mul ((gap_reg p a hr ht hu).sub
      (regular_primitive (body_reg p a true (!a) hr))))

lemma gap_bound (hx : x ∈ Ioo (-1:ℝ) 0) (hs : 0≤S)
    (h : ∀ y ∈ Ico (-1:ℝ) 0, ‖difference p a r t u y‖ ≤ S * (-y)^(-1/2:ℝ)) :
    ‖gap p a r t u x‖ ≤ 2*S := by
  have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le).mp ((root_int x).const_mul S)
  rw [gap,integral_Ioc_eq_integral_Ioo]
  apply (norm_integral_le_of_norm_le i _).trans
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.2.le,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg
        (fun y : ℝ => y^(-1/2:ℝ)),integral_rpow (.inl (by norm_num))]
    have e : (-x)^((1:ℝ)/2) ≤ 1 :=
      Real.rpow_le_one (neg_pos.mpr hx.2).le (by linarith [hx.1]) (by norm_num)
    norm_num
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact h _ ⟨(hx.1.trans hy.1).le,hy.2⟩

lemma weighted_bound {F : Wave} (hx : x ∈ Ioo (-1:ℝ) 0) (hs : 0≤S)
    (h : ∀ y ∈ Ico (-1:ℝ) 0, ‖F y‖ ≤ S * (-y)^(-5/2:ℝ)) :
    (-x)^(3/2:ℝ) * ‖∫ y in (-1:ℝ)..x, F y‖ ≤ S := by
  have y : IntervalIntegrable (fun t : ℝ => S * (-t)^(-5/2:ℝ)) volume (-1) x :=
    (continuousOn_const.mul (continuous_neg.continuousOn.rpow_const
      fun t ht => .inl (neg_ne_zero.mpr
        (mem_Iio.mp (negInterval neg_one_lt_zero hx.2 ht)).ne))).intervalIntegrable
  have z := intervalIntegral.norm_integral_le_of_norm_le (f:=F) hx.1.le
    (.of_forall fun _ hy => h _ ⟨hy.1.le,hy.2.trans_lt hx.2⟩) y
  have k := neg_pos.mpr hx.2
  have t : 0 ∉ uIcc (-x) (-(-1:ℝ)) := by
    intro n
    have m : 0 < min (-x) (-(-1:ℝ)) := lt_min k (by norm_num)
    exact (not_le.mpr m) n.1
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg
    (fun y : ℝ => y^(-5/2:ℝ)),integral_rpow (.inr ⟨by norm_num,t⟩)] at z
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (-x)^(3/2:ℝ))).trans
  have s : (-x)^(3/2:ℝ) * (-x)^(-3/2:ℝ) = 1 := by
    rw [← Real.rpow_add k]; norm_num
  norm_num
  nlinarith [congrArg (S * ·) s,show 0≤S*(-x)^(3/2:ℝ) by positivity]

theorem late_bound {H T U : ℝ → ℝ} (hd : 0<d)
    (hr : Range H d D) (ht : Range T d D) (hu : Range U d D) :
    ∃ C : ℝ, 0≤C ∧ ∀ q x, x ∈ Ioo (-1:ℝ) 0 → ‖late p a (H q) (T q) (U q) x‖ ≤ C := by
  obtain ⟨M,hM,g⟩ := field_bound p
  obtain ⟨S,hS,b⟩ := density_bounds p hd (hd.trans_le ((hr.1 0).1.trans (hr.1 0).2)) one_pos
  refine ⟨4*M*S,by positivity,?_⟩
  intro q x hx
  have z := g a _ (hd.trans_le (hr.1 q).1) _ hx.2
  have d := gap_bound p a hx hS (fun _ hy => (b (hr.1 q) (ht.1 q) (hu.1 q) _ hy a).1)
  have w (i j : Bool) (A : ℂ) (ha : ‖A‖ ≤ M * (-x)^(3/2:ℝ)) :
      ‖A * ∫ y in (-1:ℝ)..x, body p a i j (H q) (T q) (U q) y‖ ≤ M*S := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_bound hx hS
      fun _ hy => (b (hr.1 q) (ht.1 q) (hu.1 q) _ hy a).2 i j) hM
  have k := z.2.trans (mul_le_of_le_one_right hM (Real.rpow_le_one (neg_pos.mpr hx.2).le
    (by linarith [hx.1]) (by norm_num)))
  unfold late
  rw [mul_sub]
  exact ((norm_add_le _ _).trans (add_le_add (w false a _ z.1)
    ((norm_sub_le _ _).trans (add_le_add (norm_mul_le_of_le k d) (w true (!a) _ z.2))))).trans
      (le_of_eq (by ring))

end MWZ.ExchangeCharged
