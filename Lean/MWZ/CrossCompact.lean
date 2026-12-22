module
public import MWZ.CrossRegular
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Span MWZ.Wedge MWZ.Probe MWZ.Spectrum MWZ.Past
open MWZ.Strip (diameter integr_reg prim_reg weightTime)
variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a : ℝ} (ha : a<0) (eq : mag i = mag j)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)
include hk hl in
lemma bounded :
    ∃ A : ℝ, 0≤A ∧ ∀ e : ℝ, 0<e → ∀ t ∈ Ico (-1:ℝ) 0,
      ‖Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s ![t]‖ ≤ A := by
  obtain ⟨C,d,c,v⟩ := direct_growth p hl hk (!q) none s
  refine ⟨C*2^d,by positivity,fun e he t ht => ?_⟩
  by_cases b : s 0 = true
  · simp only [Tilt.tilt,Even.mask,b,ite_true,Even.bare,norm_mul]
    have u := v ![t] t ht.2 (fun i _ => by fin_cases i;exact le_rfl)
    have z : rad (![t] : Times 1) ≤ 2 := by
      have y : ‖(![t] : Times 1)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg one_pos.le]
        intro i
        fin_cases i
        change ‖t‖ ≤ 1
        rw [Real.norm_of_nonpos ht.2.le];linarith [ht.1]
      unfold rad;linarith
    have r : ‖Tilt.switch e (![t] : Times 1)‖ ≤ 1 := by
      rw [Tilt.switch,norm_real,Real.norm_of_nonneg (by positivity),Real.exp_le_one_iff]
      unfold Tilt.length;exact neg_nonpos.mpr (by positivity)
    have := Span.pos (![t] : Times 1)
    exact (mul_le_of_le_one_left (norm_nonneg _) r).trans (u.trans (by gcongr))
  · simp only [Tilt.tilt,Even.mask,ite_eq_right b,mul_zero,norm_zero]
    positivity

include hk hl eq in
theorem future_part {m : ℕ} {c : ℝ} (hc : 0<c) :
    Tendsto (fun x : ℝ × ℝ => (∫ t in (-1:ℝ)..x.2, Strip.integr p hi hj q ha s k l (Moment.path m c x.1) x t) -
      diameter x.1 * Strip.coeff p q s i j k l (Moment.path m c x.1) x.2) Wedge.joint (𝓝 0) := by
  obtain ⟨C,hC,B⟩ := Strip.uniform p hi hj q ha
  obtain ⟨A,hA,g⟩ := bounded p q hk hl s
  have v : Tendsto (fun x : ℝ × ℝ => x.1) Wedge.joint (𝓝 0) := Wedge.ht.mono_right nhdsWithin_le_nhds
  have f := v.sqrt.const_mul (A*C)
  rw [Real.sqrt_zero,mul_zero] at f
  apply squeeze_zero_norm' _ f
  filter_upwards [Wedge.start,B,(Wedge.early ha |>.comp Wedge.ht).eventually (eventually_le_atBot (-1)),
    Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx hM d n
  let e := Moment.path m c x.1
  have he : 0<e := Moment.positive_path m hc hx.1
  have D : a/x.1 ≤ -1 := d
  have r : (-1:ℝ)≤x.2 := n.1.le
  have u := (integr_reg p hi hj q ha eq s k l e hx).mono (Icc_subset_Icc_left D)
  have w := prim_reg p q s i j k l e hx.2
  rw [Strip.coeff,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (u.intervalIntegrable_of_Icc r) ((w.intervalIntegrable_of_Icc r).const_mul _)]
  apply le_trans _ (show (∫ _t in (-1:ℝ)..x.2, A*C*Real.sqrt x.1) ≤ A*C*Real.sqrt x.1 from ?_)
  · apply intervalIntegral.norm_integral_le_of_norm_le r _ intervalIntegrable_const
    apply Eventually.of_forall
    intro t ht
    have j := ht.2.trans_lt hx.2
    have h  := hM t ⟨ht.1.le,ht.2⟩
    simp only [Strip.integr,Strip.primitive]
    rw [mul_left_comm (diameter _),mul_left_comm (diameter _),← mul_sub,← mul_sub,
      weightTime,norm_mul,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,
      Real.norm_of_nonpos j.le]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (g e he t ⟨ht.1.le,j⟩) h (norm_nonneg _) hA) (by positivity : 0 ≤ (1/(-t))^4)).trans
    exact le_of_eq (by have k := j.ne;field_simp)
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by linarith [hx.2])


end MWZ.Cross
