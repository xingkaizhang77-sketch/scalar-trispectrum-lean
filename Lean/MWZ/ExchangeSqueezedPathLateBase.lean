module
public import MWZ.ExchangeArmDirect

/-! Uniform late-time domination of the subtracted direct vertices.
For 0 ≤ e ≤ 1 the common damping has quadratic contact with 1,
which retains the integrable power |t|^(-1/2) including at e = 0. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeDirect
open Clock.Bulk.SoftRetarded

abbrev late := Ioo (-1:ℝ) 0
def profile (x : ℝ) := (-x)^(-(1/2:ℝ))
def cost (C D : ℝ) := C * (3 + 30*D^2*4 + D^3*4)

lemma area : IntegrableOn profile late := by
  have j : IntervalIntegrable (fun t : ℝ => (-t)^(-(1/2:ℝ))) volume (-1) 0 := by
    simpa only [zero_sub,neg_neg,neg_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := -(-1)) (b := 0)
        (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤0)).mp j

lemma damp {e x : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hx : x ∈ late) :
    ‖InIn.damping e (-x) - 1‖ ≤ 3*‖x‖^2 ∧ ‖InIn.damping e (-x)‖ ≤ 4 := by
  have u : ‖x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_neg hx.2]
    linarith [hx.1]
  have n : ‖(e:ℂ)*↑(-x)‖ ≤ ‖x‖ := by
    rw [norm_mul,norm_real,norm_real,norm_neg,Real.norm_eq_abs e,abs_of_nonneg he.1]
    exact mul_le_of_le_one_left (norm_nonneg _) he.2
  have z := (InIn.Taylor _ (n.trans u)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) n 2) (by norm_num))
  have w : ‖InIn.damping e (-x) - 1‖ ≤ 3*‖x‖^2 := by
    simpa only [InIn.damping,neg_mul] using z
  refine ⟨w,?_⟩
  have h := norm_sub_le (InIn.damping e (-x) - 1) (-1)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at h
  linarith [show ‖x‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg x) u]

lemma local_power {x : ℝ} (hx : x ∈ late) (l M : ℝ) (A : ℂ) (a : ‖A‖ ≤ M*‖x‖^2) :
    ‖Bulk.power (ix l) x * A / (x:ℂ)^4 * Bulk.power (3/2) x‖ ≤ M * profile x := by
  have p := neg_pos.mpr hx.2
  rw [norm_mul,norm_div,norm_mul,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos p,
    norm_cpow_eq_rpow_re_of_pos p,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
  simp only [ix,mul_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,Real.rpow_zero,one_mul]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a (by positivity))
    (Real.rpow_nonneg p.le _)).trans
  rw [Real.norm_eq_abs,abs_of_neg hx.2,mul_div_assoc,mul_assoc,
    ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub p,← Real.rpow_add p]
  norm_num [profile]

lemma envelope {C D e x : ℝ} (hc : 0≤C) (hd : 0≤D) (he : e ∈ Icc (0:ℝ) 1)
    (hx : x ∈ late) (l : ℝ) :
    bound l e C D x ≤ cost C D * profile x := by
  obtain ⟨a,b⟩ := damp he hx
  have f : origin l e x ≤ 3*profile x := by
    simpa only [origin,subtracted,mul_one] using local_power hx l 3 _ a
  have g (T : Wave) (h : ‖T x‖ ≤ 1) : terms l e T x ≤ 4*profile x := by
    unfold terms subtracted
    apply local_power hx
    rw [sub_zero,norm_mul,norm_mul,norm_mul,norm_real]
    apply (mul_le_mul b (mul_le_of_le_one_right (by positivity) h) (by positivity)
      (by norm_num : (0:ℝ)≤4)).trans
    exact le_of_eq (by ring)
  have i := g (fun _ => 1) (by simp)
  have j := g (fun y => y) (by
    rw [norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
    linarith [hx.1])
  rw [bound,cost,mul_assoc C,add_mul,add_mul,mul_assoc (30 * D^2),mul_assoc (D^3)]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add f
    (mul_le_mul_of_nonneg_left i (by positivity))) (mul_le_mul_of_nonneg_left j (by positivity))) hc

end MWZ.ExchangeLate
