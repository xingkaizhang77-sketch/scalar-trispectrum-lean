module
public import MWZ.ExchangeReference
/-! Determine the possible logarithmic hard contact counterterm from
the two SK sources. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReference
open Clock.Bulk.SoftRetarded
variable {k l m t : ℝ}

abbrev quartic (f : Wave) := f =O[future] fun x => x^4

def diffLight (x : ℝ) := (external 1 (-1) (by norm_num)).f x - (external 1 1 (by norm_num)).f x

lemma light_order : quartic (fun x => diffLight x - I*(x:ℂ)^3/3) := by
  let e := fun z : ℂ => exp z - ∑ i ∈ Finset.range 4, z^i/(i.factorial:ℂ)
  have u : quartic (fun x : ℝ => e (I*x)) := by
    apply IsBigO.of_bound (Real.exp 1)
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ)<0 by norm_num)] with x hx
    have a := norm_exp_sub_sum_le_norm_mul_exp (I*x) 4
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_neg hx.2] at a
    exact a.trans (by
      rw [mul_comm,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^4),show (-x)^4=x^4 by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.1])) (by positivity))
  have v : quartic (fun x : ℝ => e (-I*x)) := by
    apply IsBigO.of_bound (Real.exp 1)
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ)<0 by norm_num)] with x hx
    have a := norm_exp_sub_sum_le_norm_mul_exp (-I*x) 4
    rw [norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_neg hx.2] at a
    exact a.trans (by
      rw [mul_comm,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^4),show (-x)^4=x^4 by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.1])) (by positivity))
  have b (z : ℂ) : bounded (fun x : ℝ => (1+z*x)/2) := by
    have c : Continuous (fun x : ℝ => (1+z*x)/2) := by fun_prop
    exact ((c.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one _
  have r := ((b (-I)).mul u).sub ((b I).mul v)
  simp only [one_mul] at r
  apply r.congr_left
  intro x
  simp only [e,diffLight,external,light,plane,extNorm,ofReal_one,one_pow,mul_one,mul_neg,
    neg_neg,Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]
  push_cast
  ring_nf
  rw [show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul]]
  ring

def χ₃ (l m : ℝ) := (-1/3:ℂ) / ((m:ℂ)^2+9/4-l^2+3*ix (-l))

def force₃ (l m : ℝ) (x : ℝ) := power (ix (-l)) x * ((-1/3:ℂ)*(x:ℂ)^3+(x:ℂ)^5*χ₃ l m)
def cubeSol (l m : ℝ) : Sol (↑(1:ℝ)) (Δ m) (force₃ l m) where
  f x := power (ix (-l)) x * (x:ℂ)^3 * χ₃ l m
  v x := (ix (-l)+3) * power (ix (-l)) x * (x:ℂ)^2 * χ₃ l m
  first x hx := by
    apply (((power_deriv _ x hx).mul ((dreal x).pow 3)).mul_const _).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [ofReal_ne_zero.mpr hx.ne]
    ring
  second x hx := by
    have e : χ₃ l m * ((m:ℂ)^2+9/4-l^2+3*ix (-l)) = (-1/3:ℂ) :=
      div_mul_cancel₀ _ (by simpa using bg_ne (-l) m)
    apply ((((power_deriv _ x hx).const_mul (ix (-l)+3)).mul ((dreal x).pow 2)).mul_const
      (χ₃ l m)).congr_deriv
    simp only [force₃,potential,ofReal_one,Pi.pow_apply]
    field_simp [ofReal_ne_zero.mpr hx.ne]
    unfold Δ ix at *
    push_cast at e ⊢
    linear_combination 3*power (-(l:ℂ)*I) x*(x:ℂ) * e +
      3*((l:ℂ)^2-m^2)*power (-(l:ℂ)*I) x * (x:ℂ) * χ₃ l m * I_sq
  cf := by
    have a : Reg (power (ix (-l))) :=
      fun t ht => (power_deriv _ _ ht).continuousAt.continuousWithinAt
    exact a.mul (continuousOn_const.mul (continuous_ofReal.pow 3).continuousOn |>.add ((continuous_ofReal.pow 5).continuousOn.mul_const _))

end MWZ.ExchangeReference
