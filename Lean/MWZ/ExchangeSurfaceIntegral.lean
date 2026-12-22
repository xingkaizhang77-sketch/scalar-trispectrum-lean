module
public import MWZ.ExchangeSurfacePhase
/-! Sharp endpoint size for the outer oscillatory moment. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open ExchangeMode ExchangeSurfaceMix Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave} {z w : ℂ}

def total (F : Wave) (T : ℝ) := ∫ x in -T..0, F x
def top (z w C : ℂ) (T : ℝ) := C*(T:ℂ)^z * exp (-(w*T))

lemma wave_norm (z : ℂ) {x : ℝ} (hx : x<0) (hw : w.re=0) :
    ‖wave z w x‖ = (-x)^z.re := by
  rw [wave,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simp [norm_exp,hw]

lemma wave_small (hz : 1/2≤z.re) (hw : w.re=0) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hm : m≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ t, -1≤t → t≤0 → ‖out z w u t‖ ≤ C * (-t) := by
  obtain ⟨C,c,g⟩ := Initial.mode_growth hu bd hm
  refine ⟨C,c,?_⟩
  intro t ht hn
  rcases hn.eq_or_lt with rfl | e
  · simp [out,mode]
  have v := (g (-t) (neg_pos.mpr e)).1
  simp only [Initial.H,neg_neg] at v
  rw [out,norm_mul,wave_norm z e hw]
  apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr e)
    (by linarith : -t≤1) hz) v (norm_nonneg _) (Real.rpow_nonneg (neg_pos.mpr e).le _)).trans_eq
  rw [← Real.sqrt_eq_rpow,mul_left_comm,Real.mul_self_sqrt (neg_pos.mpr e).le]

lemma out_cont (hz : 1/2≤z.re) (hw : w.re=0) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hm : m≠0) : ContinuousOn (out z w u) (Iic 0) := by
  intro t ht
  rcases (mem_Iic.mp ht).eq_or_lt with rfl|e
  · obtain ⟨C,_,g⟩ := wave_small hz hw hu bd hm
    have h : Tendsto (fun t : ℝ => C * (-t)) (𝓝[≤] 0) (𝓝 0) := by
      simpa only [neg_zero,mul_zero] using ((show Continuous (fun t : ℝ => C*(-t)) by fun_prop).continuousWithinAt
        (s:=Iic (0:ℝ)) (x:=0)).tendsto
    have e : out z w u 0 = 0 := by simp [out,mode]
    rw [ContinuousWithinAt,e]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (-1:ℝ)<0))] with x hx h' using g x (le_of_lt h') hx
  exact ((phase_deriv z w e).continuousAt.mul (mode_deriv hu s e).continuousAt).continuousWithinAt

lemma partial_size {F G : Wave} (d : ∀ x : ℝ, x<0 → HasDerivAt F (G x) x)
    (b : G =O[atBot] fun x : ℝ => Real.sqrt (-x)) :
    (fun T : ℝ => F (-T)) =O[atTop] (fun T => T*Real.sqrt T) := by
  obtain ⟨C,c,j⟩ := b.exists_pos
  obtain ⟨a,n⟩ := eventually_atBot.1 j.bound
  let R := min a (-1)
  have u : R ≤ a := min_le_left _ _
  have l : R<0 := (min_le_right _ _).trans_lt (by norm_num)
  apply IsBigO.of_bound (C+‖F R‖)
  filter_upwards [eventually_ge_atTop (-R), eventually_ge_atTop (1:ℝ)] with T h ht
  have p : -T ≤ R := by linarith
  have t : 0 < T := by linarith
  have v := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=F) (s:=Icc (-T) R) (f':=G) (C:=C*Real.sqrt T)
    (fun x hx => (d x (hx.2.trans_lt l)).hasDerivWithinAt)
    (fun x hx => by
      have z := n x (hx.2.trans u)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at z
      exact z.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hx.1])) c.le))
    (convex_Icc _ _) (right_mem_Icc.mpr p) (left_mem_Icc.mpr p)
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr p)] at v
  rw [Real.norm_of_nonneg (by positivity)]
  have i : 1≤T*Real.sqrt T := one_le_mul_of_one_le_of_one_le ht (Real.one_le_sqrt.mpr ht)
  nlinarith [norm_le_norm_sub_add (F (-T)) (F R),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C*Real.sqrt T by positivity) l.le,
    mul_le_mul_of_nonneg_left i (norm_nonneg (F R))]

lemma scaled_decay {R : Wave} (h : Decay 2 R) (hw : w.re=0) (hz : z.re≤5/2) :
    (fun x => wave z w x * R x) =O[atBot] fun x => Real.sqrt (-x) := by
  obtain ⟨C,c,b⟩ := h.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [b.bound,eventually_le_atBot (-1:ℝ)] with x j hx
  have h1 : 1≤ -x := by linarith
  have h2 : 0 < -x := by linarith
  rw [norm_mul,wave_norm _ (by linarith : x<0) hw,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.norm_of_nonneg (by positivity)] at j
  apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 hz) j (norm_nonneg _) (by positivity)).trans_eq
  rw [show (5:ℝ)/2=2+1/2 by norm_num,Real.rpow_add h2,Real.rpow_two,←Real.sqrt_eq_rpow,neg_sq]
  have : x≠0 := by linarith
  field_simp

end MWZ.ExchangeSurface
