module
public import MWZ.StripWindow
/-! Estimate the exact later integral before applying any frequency filters. -/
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
def weightTime (t : ℝ) := (-1/(t:ℂ))^4
def integr (k l : Vec) (e : ℝ) (x : ℝ × ℝ) : Wave :=
  fun t => weightTime t * (late p q s k l e t * kernel p hi hj q ha x t)
def primitive (i j k l : Vec) (e b : ℝ) : Wave :=
  fun t => weightTime t * (late p q s k l e t * model p q i j (t,b))
def coeff (i j k l : Vec) (e b : ℝ) :=
  ∫ t in (-1:ℝ)..b, primitive p q s i j k l e b t
def measured (k l : Vec) (e : ℝ) (x : ℝ × ℝ) :=
  ∫ t in a/x.1..x.2, integr p hi hj q ha s k l e x t

lemma time_reg {u v : ℝ} (hv : v<0) : ContinuousOn weightTime (Icc u v) :=
  (continuousOn_const.div Complex.continuous_ofReal.continuousOn
    (fun _ ht => ofReal_ne_zero.mpr (ht.2.trans_lt hv).ne)).pow 4

include eq in
lemma integr_reg (k l : Vec) (e : ℝ) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) :
    ContinuousOn (integr p hi hj q ha s k l e x) (Icc (a/x.1) x.2) :=
  (time_reg hx.2).mul ((late_reg p q s k l e (div_neg_of_neg_of_pos ha hx.1) hx.2).mul
    (kernel_reg p hi hj q ha eq hx))

lemma prim_reg (i j k l : Vec) (e : ℝ) {b : ℝ} (hb : b<0) :
    ContinuousOn (primitive p q s i j k l e b) (Icc (-1:ℝ) b) :=
  (time_reg hb).mul ((late_reg p q s k l e (by norm_num : (-1:ℝ)<0) hb).mul
    ((model_reg p q i j b hb).mono (fun _ ht => ht.2.trans_lt hb)))

include hk hl he he' in
theorem past :
    Tendsto (fun x : ℝ × ℝ => ∫ t in a/x.1..(-1:ℝ), integr p hi hj q ha s k l e x t)
      joint (𝓝 0) := by
  obtain ⟨C,hC,B⟩ := FutureRate.uniform p hi hj q ha
  obtain ⟨A,c,g⟩ := FutureRate.later_bound p q hk hl he he' s
  have v : Tendsto (fun x : ℝ × ℝ => x.1) joint (𝓝 0) := Wedge.ht.mono_right nhdsWithin_le_nhds
  have f := v.sqrt.const_mul (A*C)
  rw [Real.sqrt_zero,mul_zero] at f
  apply squeeze_zero_norm' _ f
  filter_upwards [start,B,(Wedge.early ha |>.comp Wedge.ht).eventually (eventually_le_atBot (-1)),
    Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx m d n
  let G := fun t => late p q s k l e t * kernel p hi hj q ha x t
  have j (t : ℝ) (ht : t ∈ Icc (a/x.1) (-1)) : ‖G t‖ ≤ (A*C*Real.sqrt x.1)*t^2 := by
    have ht' : t ∈ Icc (a/x.1) x.2 := ⟨ht.1,ht.2.trans n.1.le⟩
    simp only [G,kernel,norm_mul,Mean.unit p q hx.1,one_mul]
    apply (mul_le_mul (g t (ht'.2.trans_lt hx.2)) (m t ht') (norm_nonneg _) c).trans
    exact le_of_eq (by ring)
  have h := FutureRate.invbound d (by norm_num : (-1:ℝ)<0) _ (by positivity) G j
  rw [neg_neg,div_one] at h
  exact h

include hk hl he he' eq in
theorem future_part :
    Tendsto (fun x : ℝ × ℝ => (∫ t in (-1:ℝ)..x.2, integr p hi hj q ha s k l e x t) -
      diameter x.1 * coeff p q s i j k l e x.2) joint (𝓝 0) := by
  obtain ⟨C,hC,B⟩ := uniform p hi hj q ha
  obtain ⟨A,c,g⟩ := FutureRate.later_bound p q hk hl he he' s
  have v : Tendsto (fun x : ℝ × ℝ => x.1) joint (𝓝 0) := Wedge.ht.mono_right nhdsWithin_le_nhds
  have f := v.sqrt.const_mul (A*C)
  rw [Real.sqrt_zero,mul_zero] at f
  apply squeeze_zero_norm' _ f
  filter_upwards [start,B,(Wedge.early ha |>.comp Wedge.ht).eventually (eventually_le_atBot (-1)),
    Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx m d n
  have D : a/x.1 ≤ -1 := d
  have r : (-1:ℝ)≤x.2 := n.1.le
  have u := (integr_reg p hi hj q ha eq s k l e hx).mono (Icc_subset_Icc_left D)
  have w := prim_reg p q s i j k l e hx.2
  rw [coeff,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (u.intervalIntegrable_of_Icc r) ((w.intervalIntegrable_of_Icc r).const_mul _)]
  apply le_trans _ (show (∫ _t in (-1:ℝ)..x.2, A*C*Real.sqrt x.1) ≤ A*C*Real.sqrt x.1 from ?_)
  · apply intervalIntegral.norm_integral_le_of_norm_le r _ intervalIntegrable_const
    apply Eventually.of_forall
    intro t ht
    have j := ht.2.trans_lt hx.2
    have h := m t ⟨ht.1.le,ht.2⟩
    simp only [integr,primitive]
    rw [mul_left_comm (diameter _),mul_left_comm (diameter _),← mul_sub,← mul_sub,
      weightTime,norm_mul,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,
      Real.norm_of_nonpos j.le]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (g t j) h (norm_nonneg _) c) (by positivity : 0 ≤ (1/(-t))^4)).trans
    exact le_of_eq (by have k := j.ne;field_simp)
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by linarith [hx.2])

include hk hl he he' eq in
theorem each :
    Tendsto (fun x : ℝ × ℝ => measured p hi hj q ha s k l e x -
      diameter x.1 * coeff p q s i j k l e x.2) joint (𝓝 0) := by
  have m := (past p hi hj q ha he he' hk hl s).add (future_part p hi hj q ha eq he he' hk hl s)
  rw [zero_add] at m
  apply m.congr'
  filter_upwards [start,(Wedge.early ha |>.comp Wedge.ht).eventually (eventually_le_atBot (-1)),
    Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx d n
  have D : a/x.1 ≤ -1 := d
  have r : (-1:ℝ)≤x.2 := n.1.le
  have g := integr_reg p hi hj q ha eq s k l e hx
  rw [← add_sub_assoc,intervalIntegral.integral_add_adjacent_intervals
    ((g.mono (Icc_subset_Icc_right r)).intervalIntegrable_of_Icc D)
    ((g.mono (Icc_subset_Icc_left D)).intervalIntegrable_of_Icc r)]
  rfl
end MWZ.Strip
