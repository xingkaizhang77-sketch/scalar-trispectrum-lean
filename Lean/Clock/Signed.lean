module
public import Clock.CommonMoment
public import Clock.Paper

/-! Preserve the complex orientation until after the coherent sum.
No division by a coupling, by a trigonometric factor or by the total signal. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD

private lemma scaled_shape {w : ℝ} (hw : 0 < w) (r t u : ℂ) :
    Tendsto (fun n : ℝ => InIn.shapeTerm (n*w) r t u / (n:ℂ)) atTop (𝓝 (ix w)) := by
  have hn : ix w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hw.ne') I_ne_zero
  have z := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.pow 2).div
    (linear_limit w (-(3/2))) hn
  have e := (linear_limit w (1/2+(1/r+1/t+1/u))).add (z.div_const (r*t*u))
  simp only [ofReal_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  simp only [Pi.div_apply,InIn.shapeTerm,s,ofReal_inv,← sub_eq_add_neg,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp [ofReal_ne_zero.mpr h.ne']
  ring

lemma four_complex {l m : ℝ} (hm : 0 < m) (hl : m < l) (r t u : ℂ) :
    Tendsto (fun n : ℝ => (n:ℂ) * four (n*l) (n*m) r t u / turn (δ (n*l) (n*m))) atTop
      (𝓝 (↑(Real.pi * Real.sqrt (l/m) / (l+m)):ℂ)) := by
  have e := (joint_complex hm hl).mul ((scaled_shape (sub_pos.mpr hl) r t u).div_const I)
  have hd := sub_pos.mpr hl
  have he : (↑(Real.pi * Real.sqrt (l/m) / (l^2-m^2)):ℂ) * (ix (l-m) / I) =
      ↑(Real.pi * Real.sqrt (l/m) / (l+m)) := by
    rw [ix,mul_div_cancel_right₀ _ I_ne_zero,← ofReal_mul,sq_sub_sq]
    congr 1
    field_simp
  rw [he] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [mul_sub,joint,InIn.angle,four,Q,InIn.shapeTerm]
  field_simp [ofReal_ne_zero.mpr hn.ne',I_ne_zero]

lemma three_complex (c : ℝ) {l m : ℝ} (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => (n:ℂ)^2 * three (1-c) (n*l) (n*m) / turn (δ (n*l) (n*m))) atTop
      (𝓝 (((Real.pi * Real.sqrt (l/m) / (l^2-m^2) / 4 * (c * amplitude (1-c) l m)) : ℝ) : ℂ)) := by
  have hw := sub_pos.mpr hl
  have h : ix (l-m) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hw.ne') I_ne_zero
  have r := (linear_limit (l-m) (5/2)).div (linear_limit (l-m) (-(3/2))) h
  rw [div_self h] at r
  have e := (((joint_complex hm hl).div_const 4).mul
    ((vertexLimit (1-c) l m hm hl).const_mul (c:ℂ))).mul r
  rw [mul_one,← ofReal_mul,← ofReal_ofNat,← ofReal_div,← ofReal_mul] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,joint,InIn.angle,three,sk,J,mul_sub,← sub_eq_add_neg,ofReal_sub,ofReal_one,ofReal_ofNat,
    sub_sub_cancel,div_div_div_cancel_right₀ (ofReal_ne_zero.mpr hn.ne')]
  ring
end Clock.BD

namespace Clock.Paper
open InIn

theorem sum_complex {α c l m r t u : ℝ} (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (G : FourGraphs α c l m r t u) (h : Response l m r t u (Bulk.SK.physical l m r t u)) :
    Tendsto (fun n : ℝ => (n:ℂ)*graphSum α c l m r t u n / BD.turn (δ (n*l) (n*m))) atTop
      (𝓝 (↑(Real.pi * Real.sqrt (l/m) / (l+m) * total (1-c) l m (shape l m r t u)):ℂ)) := by
  have e := (BD.four_complex hm hl r t u).mul
    (soft_asymptotic (1-c) l m r t u hl hm hs ar.le at'.le au.le _ h)
  rw [← ofReal_mul] at e
  apply e.congr'
  have hw := sub_pos.mpr hl
  filter_upwards [eventually_gt_atTop 0,(BD.q_limit _ hw r t u).eventually (lt_mem_nhds
    (by positivity : 0 < 2*Real.pi*(l-m)^2))] with n hn hv
  have he : Q (n*l-n*m) r t u ≠ 0 := by
    intro hz
    simp [mul_sub,hz] at hv
  rw [graphSum_eq ha G hn]
  unfold BD.four softResult
  generalize Q (n*l-n*m) r t u = q at he ⊢
  field_simp
end Clock.Paper
