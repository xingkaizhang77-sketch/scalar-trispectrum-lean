module
public import MWZ.ExchangeSurfaceMixRate
public import MWZ.ExchangeChargedLate

/-! A global quadratic bound for the past coefficient, with no lower
bound on the absolute value of the initial time. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurfaceMix
open ExchangeMode Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave} (l : ℝ)

lemma density_bound (hu : Free r (Δ m) u du) (hm : m ≠ 0) (hs : s^2=1) :
    ∃ S : ℝ, 0≤S ∧ ∀ y ∈ Ico (-1:ℝ) 0,
      ‖density u (src l r s hs) y‖ ≤ S * (-y)^(-5/2:ℝ) := by
  obtain ⟨A,hA,a⟩ := (free_control hu hm (-1)).1
  obtain ⟨B,hB,b⟩ := bounded_charge (-1) l r s (by exact_mod_cast hs)
  refine ⟨A*B,by positivity,?_⟩
  intro y hy
  have yp := neg_pos.mpr hy.2
  rw [density,norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hy.2]
  apply (div_le_div_of_nonneg_right (mul_le_mul (a y hy.1 hy.2) (b y hy.1 hy.2)
    (norm_nonneg _) (by positivity)) (by positivity : 0≤(-y)^4)).trans
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul yp.le,div_eq_mul_inv,
    ← Real.rpow_natCast (x:= -y) 4,← Real.rpow_neg yp.le]
  have e : (-y)^((3:ℕ)*(1/2:ℝ)) * (-y)^(-(4:ℕ):ℝ) = (-y)^(-5/2:ℝ) := by
    rw [← Real.rpow_add yp]
    norm_num
  rw [← e]
  exact le_of_eq (by ring)

lemma near_bound (hu : Free r (Δ m) u du) (hm : m ≠ 0) (hs : s^2=1) :
    ∃ B : ℝ, ∀ x ∈ Ioo (-1:ℝ) 0, ‖remPast l r s hs u x‖ * x^2 ≤ B := by
  obtain ⟨S,hS,b⟩ := density_bound l hu hm hs
  let K := SoftRetarded.past (-1) u (src l r s hs)
  refine ⟨S+‖K‖,?_⟩
  intro x hx
  have y := ExchangeCharged.weighted_bound hx hS b
  have t : x^2 ≤ (-x)^(3/2:ℝ) := by
    rw [← neg_sq,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr hx.2) (by linarith [hx.1]) (by norm_num)
  rw [remPast,intervalIntegral.integral_symm]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (sq_nonneg x)).trans
  rw [add_mul,norm_neg,mul_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans y)
    (mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [hx.1,hx.2]))

lemma remPast_reg (hu : Free r (Δ m) u du) (hs : s^2=1) :
    Bulk.Reg (remPast l r s hs u) :=
  fun _ hx => (remPast_d l hu hs hx).continuousAt.continuousWithinAt

lemma global_bound (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    (hr : 0 < r) (hs : s^2=1) :
    ∃ B : ℝ, ∀ T : ℝ, 0<T → ‖remPast l r s hs u (-T)‖ * T^2 ≤ B := by
  obtain ⟨b,j⟩ := near_bound l hu hm hs
  obtain ⟨c,hh⟩ := IsBigO.bound (remPast_decay l hu bd hr hs)
  obtain ⟨a,ha⟩ := eventually_atBot.1 hh
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a (-1:ℝ))
    (((remPast_reg l hu hs).mono (show Icc a (-1:ℝ) ⊆ Iio 0 from fun _ h => h.2.trans_lt neg_one_lt_zero)).norm.mul
      (continuousOn_id.pow 2))
  refine ⟨max c (max b d),?_⟩
  intro T hT
  rcases le_or_gt (-T) a with h|h
  · apply le_max_of_le_left
    have w := ha (-T) h
    rw [neg_neg,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(T^2)⁻¹),← div_eq_mul_inv] at w
    exact (le_div_iff₀ (by positivity : 0<T^2)).mp w
  apply le_max_of_le_right
  rcases lt_or_ge (-1:ℝ) (-T) with t|t
  · exact le_max_of_le_left (by simpa only [neg_sq] using j (-T) ⟨t,neg_lt_zero.mpr hT⟩)
  apply le_max_of_le_right
  have e := hd (-T) ⟨h.le,t⟩
  simpa only [Pi.mul_apply,Pi.pow_apply,id,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)),neg_sq] using e

end MWZ.ExchangeSurfaceMix
