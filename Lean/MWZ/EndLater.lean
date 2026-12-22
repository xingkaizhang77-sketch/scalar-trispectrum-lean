module
public import MWZ.EndSmall
/-! The later vertex has to be summed before bounding the integrand
at zero. This step includes the non-derivative mixing. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

include eq hl in
lemma small (b a : Bool) : IntegrableOn (selected p q k l y v a₀ b a) (Ioc 0 1) := by
  obtain ⟨R⟩ := available p
  obtain ⟨C,c,g⟩ := late_sum p hl eq q y a₀ v b a
  have s := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : -1 < -(1/2:ℝ))
  apply (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp s).const_mul
    (C*R.v)).mono' ((second_cont p hl q y a₀ v k b a).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable
      measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := (mem_Ioc.mp ht).1
  have j : ‖massive (!a) (mag l) p.m t‖ ≤ r 1 (-t)^6 * R.v := by
    have z := (R.h.2 _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hl) (neg_lt_zero.mpr h))).1
    have m : ‖mode (mag l) p.m (-t)‖ ≤ r 1 (-t)^6 * R.v := by
      rw [mode,norm_mul,mode_weight one_pos (neg_lt_zero.mpr h),Real.one_rpow,one_mul]
      exact mul_le_mul_of_nonneg_left z (by positivity)
    cases a <;> simpa [massive] using m
  rw [selected,norm_mul,norm_mul,jac,norm_inv,norm_pow,norm_real,Real.norm_of_nonneg h.le]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (g t ht) (by positivity)) j (norm_nonneg _)
    (by positivity)).trans
  have m : r 1 (-t)^8 * r 1 (-t)^6 = t^((7:ℝ)/2) := by
    rw [← pow_add,r,neg_neg,div_one,← Real.rpow_mul_natCast h.le]
    norm_num
  have d : (t^4)⁻¹ * t^((7:ℝ)/2) = t^(-(1/2:ℝ)) := by
    rw [show -(1/2:ℝ) = 7/2-4 by norm_num,Real.rpow_sub h,Real.rpow_ofNat]
    ring
  rw [← d,← m]
  exact le_of_eq (by ring)

include hl eq in
lemma big (b a : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 1≤t → ‖selected p q k l y v a₀ b a t‖ ≤ C * t^order y b := by
  have h (j : Bool) : ∃ B : ℝ, 0≤B ∧ ∀ t : ℝ, 1≤t →
      ‖jac t * vertex p k l q y v b t j * massive (!a) (mag l) p.m t‖ ≤ B * t^order y b := by
    obtain ⟨B,c,g⟩ := envelope p q y hl b j (!a)
    refine ⟨B,c,fun t ht => ?_⟩
    have w := zero_lt_one.trans_le ht
    rw [resolve p q y v eq b j (!a) w,norm_mul,carrier_norm w (by simp [omega_re]),expo_re,mul_comm B]
    exact mul_le_mul_of_nonneg_left (g 0 ⟨le_rfl,le_rfl⟩ t ht).1 (by positivity)
  obtain ⟨A,hA,g⟩ := h true
  obtain ⟨B,hB,i⟩ := h false
  refine ⟨A+B,by positivity,fun t ht => ?_⟩
  rw [selected,Fintype.sum_bool,mul_add,add_mul,add_mul]
  have v1 (c : Bool) (w : ℂ) : ‖jac t * ((if b then mask a₀ c else mask a₀ a) * w) * massive (!a) (mag l) p.m t‖ ≤
      ‖jac t * w * massive (!a) (mag l) p.m t‖ := by
    rw [mul_left_comm, mul_assoc, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    split <;> exact mask_le _ _
  exact (norm_add_le _ _).trans (add_le_add ((v1 _ _).trans (g t ht)) ((v1 _ _).trans (i t ht)))

include hl eq in
theorem later_bound (b a : Bool) : Later (order y b) (selected p q k l y v a₀ (!b) a) := by
  have c := second_cont p hl q y a₀ v k (!b) a
  refine ⟨c,small p hl eq q y a₀ v _ _,?_⟩
  obtain ⟨C,_,g⟩ := big p hl eq q y a₀ v (!b) a
  apply ((integrableOn_Ioi_rpow_of_lt (pair_lt y b) one_pos).const_mul C).mono'
  · have r : ContinuousOn (fun t : ℝ => t^(order y b-1)) (Ioi 1) :=
      continuousOn_id.rpow_const fun t ht => .inl (zero_lt_one.trans (mem_Ioi.mp ht)).ne'
    exact (r.mul (c.norm.mono (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_add h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g t (mem_Ioi.mp ht).le) (by positivity)
end MWZ.Branch
