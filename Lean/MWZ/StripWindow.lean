module
public import MWZ.StripCubic
public import MWZ.FutureRate
/-! Finite windows and rescalings on the later side of the cut. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Span MWZ.Wedge
variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a e : ℝ} (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)

abbrev diameter (h : ℝ) := (h:ℂ)^(3/2:ℂ)
def kernel (x : ℝ × ℝ) (t : ℝ) :=
  Mean.cycle p q x.1 * (Even.stripKernel p q hi hj ha (x.1*t,x.1*x.2) / diameter x.1)
def late (k l : Vec) (e : ℝ) (t : ℝ) :=
  Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s ![t]

lemma late_reg (k l : Vec) (e : ℝ) {u v : ℝ} (hu : u<0) (hv : v<0) :
    ContinuousOn (late p q s k l e) (Icc u v) := by
  have g := Common.regular (restrictTo u v hu hv) e
    (Even.mask_reg _ true 0 (direct_reg _ p k l (!q) none))
  apply (g s).comp (f:=fun t => (![t] : Times 1))
  · apply Continuous.continuousOn
    apply continuous_pi
    intro r
    fin_cases r
    exact continuous_id
  · intro t ht r _
    fin_cases r
    exact ht

include eq in
theorem kernel_reg {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) :
    ContinuousOn (kernel p hi hj q ha x) (Icc (a/x.1) x.2) := by
  have m : a ≤ x.1 * (Even.R a x).a := by
    rw [Even.R,← start_eq _ hx.1,window_eq ha hx.2]
    exact le_rfl
  have v (b : Bool) : ContinuousOn (Even.val p q hi hj ha x b) (Icc (a/x.1) x.2) := by
    have w := Mean.continuous (Even.R a x) p hi hj q b ha eq hx.1 m
    have g : Mean.normalized (Even.R a x) p hi hj q ha x.1 b = Even.val p q hi hj ha x b := by
      funext y
      simp only [Even.R,Even.val,Mean.normalized,past_eq]
    rw [g] at w
    have e₁ : (Even.R a x).a = a/x.1 := by rw [Even.R,back,dite_eq_left hx.1,window_eq ha hx.2];rfl
    rw [e₁,Even.R,past_eq,window_eq ha hx.2] at w
    exact w
  apply ((v true).sub (v false) |>.const_mul (Mean.cycle p q x.1)).congr
  intro t ht
  have n := ht.2.trans_lt hx.2
  have z : (x.1*t,x.1*x.2).1 < 0 ∧ (x.1*t,x.1*x.2).2 < 0 :=
    ⟨mul_neg_of_pos_of_neg hx.1 n,mul_neg_of_pos_of_neg hx.1 hx.2⟩
  simp only [kernel,Pi.sub_apply,Even.val,Mean.normalized,← sub_div,window_eq ha hx.2]
  rw [← Even.strip_eq _ _ _ _ _ z]
  rfl

lemma square (h : ℝ) (hh : 0<h) : diameter h * diameter h = (h:ℂ)^3 := by
  rw [diameter,← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
      show (3/2:ℂ)+3/2=((3:ℕ):ℂ) by norm_num, cpow_natCast]
lemma uniform :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x in joint, ∀ t ∈ Icc (-1:ℝ) x.2,
      ‖kernel p hi hj q ha x t - diameter x.1 * model p q i j (t,x.2)‖ ≤
         C * Real.sqrt x.1 * t^4 := by
  obtain ⟨C,hC,B⟩ := (show (fun z => Even.stripKernel p q hi hj ha z - model p q i j z)
    =O[sector] fun z => z.1^4 from fourth p hi hj q ha).exists_pos
  obtain ⟨s,hs,r,hr,m⟩ := mem_prod_iff.mp (eventually_inf_principal.mp B.bound)
  obtain ⟨y,hy,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  refine ⟨C,hC,?_⟩
  filter_upwards [start,both.eventually hr,
    Wedge.ht.eventually (Ioo_mem_nhdsGT (neg_pos.mpr hy)),
    Wedge.ht.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))] with x hx v d e
  intro t ht
  have h := hx.1
  have f := ht.2.trans_lt hx.2
  have g := m (show (x.1*t,x.1*x.2) ∈ s ×ˢ r from
    ⟨k ⟨by nlinarith [ht.1,d.2],mul_neg_of_pos_of_neg h f⟩,v⟩) (mul_le_mul_of_nonneg_left ht.2 h.le)
  have n : diameter x.1 ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr h.ne'))
  have c : diameter x.1 * model p q i j (t,x.2) =
      (x.1:ℂ)^3 * model p q i j (t,x.2) / diameter x.1 := by
    rw [eq_div_iff n,mul_right_comm,square _ h]
  rw [kernel,c,← mul_div_assoc,← sub_div,
    ← scale p q i j h f hx.2,← mul_sub,norm_div,norm_mul,Mean.unit p q h,one_mul,
    diameter,norm_cpow_eq_rpow_re_of_pos h]
  apply (div_le_div_of_nonneg_right g (Real.rpow_nonneg h.le _)).trans
  change C * ‖(x.1*t)^4‖ / x.1 ^ (3/2:ℂ).re ≤ _
  rw [Real.norm_of_nonneg (by positivity : 0≤ (x.1*t)^4),
    show (3/2:ℂ).re=(1:ℝ)+1/2 by norm_num,Real.rpow_add h,Real.rpow_one,
    ← Real.sqrt_eq_rpow,div_le_iff₀ (by positivity)]
  rw [mul_pow,show C*Real.sqrt x.1*t^4*(x.1*Real.sqrt x.1) = C*(x.1^2*t^4)
    by linear_combination C*t^4*x.1*Real.sq_sqrt h.le]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.le e.2.le (by decide : 2≤4))
      (by positivity)) hC.le
end MWZ.Strip
