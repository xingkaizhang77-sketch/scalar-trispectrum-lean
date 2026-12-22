module
public import MWZ.RateRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! An individual damped past integral. Keep the diagonal boundary term when the switching function itself, rather than its difference, is integrated. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past.Early
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {β e t : ℝ} {f : Wave} (A : Early β f)

lemma exp_bound (he : 0≤e) (ht : 0≤t) {j : ℕ} (hj : j≤2) : ‖part e 0 t j‖ ≤ 4 := by
  have a := part_bound he (le_refl 0) ht j 0
  interval_cases j <;> norm_num [Nat.factorial] at a ⊢ <;> linarith

lemma exp_tail (he : 0<e) (ht : 0<t) {j : ℕ} (hj : j≤1) :
    ‖part e 0 t j‖ ≤ (12/e^2) / t^2 := by
  rw [← div_mul_eq_div_div,le_div_iff₀ (by positivity)]
  have a := part_bound he.le (le_refl 0) ht.le j 2
  rw [mul_pow,mul_comm _ ‖_‖] at a
  interval_cases j <;> norm_num [Nat.factorial] at a <;> linarith

lemma exp0 (e : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x => part e 0 x 0) (part e 0 t 1/t) t := by
  simp only [part,pow_zero,one_mul,pow_one,ofReal_zero,sub_zero]
  apply (((dreal t).const_mul (-(e:ℂ))).cexp).congr_deriv
  have := ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma exp1 (e : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x => part e 0 x 1) ((part e 0 t 1 + part e 0 t 2)/t) t := by
  simp only [part,pow_one,ofReal_zero,sub_zero]
  have g := (dreal t).const_mul (-(e:ℂ))
  apply (g.mul g.cexp).congr_deriv
  have := ofReal_ne_zero.mpr ht.ne'
  field_simp

def pU (e t : ℝ) := (part e 0 t 0 * A.d - (part e 0 t 1 + A.p * part e 0 t 0)/t) / A.d^2
def pV (e t : ℝ) := (part e 0 t 2 + 2*A.p*part e 0 t 1 + A.p*(A.p-1)*part e 0 t 0) / A.d^2
def pcorr (e t : ℝ) := A.pU e t * A.R t - A.pV e t * f t / (t:ℂ)^2
def pprimitive (e t : ℝ) := A.pU e t * f t

lemma pdifferentiate (e : ℝ) (h : 1≤t) :
    HasDerivAt (A.pprimitive e) (part e 0 t 0 * f t + A.pcorr e t) t := by
  have ht : 0<t := by linarith
  have i := ofReal_ne_zero.mpr ht.ne'
  have j := A.hd
  have g := exp0 e ht
  have w := exp1 e ht
  apply (((((g.mul_const A.d).sub ((w.add (g.const_mul A.p)).div
    (dreal t) i)).div_const (A.d^2))).mul (A.deriv t h)).congr_deriv
  simp only [pcorr,pU,pV,Pi.sub_apply,Pi.div_apply,Pi.add_apply]
  field_simp
  ring

lemma pU_bound (h : 1≤t) {L : ℝ} (a : ‖part e 0 t 0‖ ≤ L) (b : ‖part e 0 t 1‖ ≤ L) :
    ‖A.pU e t‖ ≤ L * A.M := by
  have k : 0<t := by linarith
  rw [pU,M,norm_div,norm_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_div,norm_real,Real.norm_of_nonneg k.le,mul_add L,mul_add L]
  refine add_le_add (mul_le_mul_of_nonneg_right a (norm_nonneg _)) ?_
  apply (div_le_self (norm_nonneg _) h).trans
  apply (norm_add_le _ _).trans
  rw [mul_one,norm_mul,mul_comm L ‖A.p‖]
  exact add_le_add b (mul_le_mul_of_nonneg_left a (norm_nonneg _))

lemma pV_bound (he : 0≤e) (ht : 0≤t) : ‖A.pV e t‖ ≤ A.N := by
  rw [pV,N,norm_div,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_mul (A.p*(A.p-1))]
  refine add_le_add ((norm_add_le _ _).trans ?_) (mul_le_mul_of_nonneg_left
    (exp_bound he ht (by decide)) (norm_nonneg _))
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  exact add_le_add (exp_bound he ht (by decide))
    (mul_le_mul_of_nonneg_left (exp_bound he ht (by decide)) (by positivity))
lemma pcorr_le (he : 0≤e) (h : 1≤t) :
    ‖A.pcorr e t‖ ≤ A.cost*t^(β-2) := by
  have ht : 0<t := by linarith
  have i := A.pU_bound h (exp_bound he ht.le (by decide : 0≤2)) (exp_bound he ht.le (by decide))
  rw [cost,add_mul,add_mul,pcorr]
  apply (norm_sub_le _ _).trans
  rw [← div_mul_eq_mul_div (A.pV e t), norm_mul (A.pU _ _),mul_assoc (4*A.M)]
  refine add_le_add (mul_le_mul i (A.rem t h) (norm_nonneg _) ((norm_nonneg _).trans i))
    (A.scale h ?_)
  rw [norm_div,norm_pow,norm_real,Real.norm_of_nonneg ht.le]
  exact div_le_div_of_nonneg_right (A.pV_bound he ht.le) (sq_nonneg _)

lemma phigh (he : 0<e) :
    Tendsto (A.pprimitive e) atTop (𝓝 0) := by
  have k : β-2 < 0 := by linarith [A.order]
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr k)).const_mul (12/e^2*A.M*A.C)
  rw [neg_neg,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have p : 0<t := by linarith
  apply A.scale ht
  rw [mul_div_right_comm]
  exact A.pU_bound ht (exp_tail he p (by decide)) (exp_tail he p (by decide))

end MWZ.Past.Early

