module
public import Clock.InitialMode

/-! A single bound for both normalized heavy components over the entire
positive half-line. Glue the mode energy estimate near the future endpoint
to the incoming bounds in the past. -/
open Complex Filter
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

theorem mode_growth {r m s : ℝ} {u du : Wave} (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hm : m ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 0 < T →
      ‖H u T‖ ≤ K * Real.sqrt T ∧ ‖J u du T‖ ≤ K * Real.sqrt T * (1 + T⁻¹) := by
  obtain ⟨A,hA,U⟩ := (H_bound bd).exists_pos
  obtain ⟨B,hB,V⟩ := (J_bound bd).exists_pos
  obtain ⟨R,hR⟩ := eventually_atTop.mp (U.bound.and (V.bound.and (eventually_ge_atTop 1)))
  obtain ⟨⟨C,hC,P⟩,⟨D,hD,Q⟩⟩ := free_control hu hm (-R)
  let K := A+B+C+D
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro T ht
  rcases le_total R T with h|h
  · obtain ⟨a,b,c⟩ := hR T h
    simp only [norm_one,mul_one] at a b
    have k : K ≤ K*Real.sqrt T := le_mul_of_one_le_right hK (Real.one_le_sqrt.mpr c)
    refine ⟨a.trans ((show A ≤ K by unfold K; linarith).trans k),?_⟩
    exact b.trans (((show B ≤ K by unfold K; linarith).trans k).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))))
  · have p := P (-T) (neg_le_neg h) (neg_lt_zero.mpr ht)
    have q := Q (-T) (neg_le_neg h) (neg_lt_zero.mpr ht)
    have sqrt : Real.sqrt (T^3) = Real.sqrt T * T := by
      rw [show T^3=T*T^2 by ring,Real.sqrt_mul ht.le,Real.sqrt_sq ht.le]
    rw [neg_neg,sqrt,← mul_assoc] at p q
    constructor
    · rw [H,norm_div,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ht,div_le_iff₀ ht]
      exact p.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold K;linarith) (by positivity)) ht.le)
    · have hn := ofReal_ne_zero.mpr ht.ne'
      rw [show J u du T = (logDeriv du (-T)-u (-T))/(T:ℂ)^2 by
        unfold J logDeriv
        rw [ofReal_neg]
        field_simp,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht,
        div_le_iff₀ (sq_pos_of_pos ht)]
      apply ((norm_sub_le _ _).trans (add_le_add q p)).trans
      rw [← add_mul,← add_mul]
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show D+C ≤ K by unfold K;linarith) (Real.sqrt_nonneg T))
        ht.le).trans
      rw [mul_assoc (K*Real.sqrt T) (1+T⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul,one_mul,sq,inv_mul_cancel_left₀ ht.ne']
      exact le_add_of_nonneg_left (by positivity)
end Clock.Bulk.SK.Initial
