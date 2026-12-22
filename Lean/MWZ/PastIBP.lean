module
public import MWZ.PastGap
/-! A primitive for the ordered early tail. Only one derivative
of the demodulated amplitude is needed. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Spectrum

structure Early (β : ℝ) (f : Wave) where
  d : ℂ
  hd : d ≠ 0
  p : ℂ
  R : Wave
  C : ℝ
  c : 0 ≤ C
  order : β < 1
  deriv (t : ℝ) (h : 1≤t) : HasDerivAt f ((d+p/t)*f t + R t) t
  bound (t : ℝ) (h : 1≤t) : ‖f t‖ ≤ C*t^β
  rem (t : ℝ) (h : 1≤t) : ‖R t‖ ≤ C*t^(β-2)
  meas : AEStronglyMeasurable R (volume.restrict (Ioi 1))

namespace Early
variable {β e z t : ℝ} {f : Wave} (A : Early β f)

def U (e z t : ℝ) := (D e z t 0 * A.d - (D e z t 1 + A.p * D e z t 0)/t) / A.d^2
def V (e z t : ℝ) := (D e z t 2 + 2*A.p*D e z t 1 + A.p*(A.p-1)*D e z t 0) / A.d^2
def corr (e z t : ℝ) := A.U e z t * A.R t - A.V e z t * f t / (t:ℂ)^2
def primitive (e z t : ℝ) := A.U e z t * f t

lemma differentiate (e z : ℝ) (h : 1≤t) :
    HasDerivAt (A.primitive e z) (D e z t 0 * f t + A.corr e z t) t := by
  have ht : 0<t := by linarith
  have i := ofReal_ne_zero.mpr ht.ne'
  have j := A.hd
  have g := deriv0 e z ht
  have w := deriv1 e z ht
  apply (((((g.mul_const A.d).sub ((w.add (g.const_mul A.p)).div
    (dreal t) i)).div_const (A.d^2))).mul (A.deriv t h)).congr_deriv
  simp only [corr,U,V,Pi.sub_apply,Pi.div_apply,Pi.add_apply]
  field_simp
  ring

def M := (‖A.d‖ + (1+‖A.p‖)) / ‖A.d‖^2
def N := (4 + 2*‖A.p‖*4 + ‖A.p*(A.p-1)‖*4) / ‖A.d‖^2
lemma Mpos : 0≤A.M := by unfold M; positivity
lemma U_bound (h : 1≤t) {L : ℝ} (a : ‖D e z t 0‖ ≤ L) (b : ‖D e z t 1‖ ≤ L) :
    ‖A.U e z t‖ ≤ L * A.M := by
  have k : 0<t := by linarith
  rw [U,M,norm_div,norm_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_div,norm_real,Real.norm_of_nonneg k.le,mul_add L,mul_add L]
  refine add_le_add (mul_le_mul_of_nonneg_right a (norm_nonneg _)) ?_
  apply (div_le_self (norm_nonneg _) h).trans
  apply (norm_add_le _ _).trans
  rw [mul_one,norm_mul,mul_comm L ‖A.p‖]
  exact add_le_add b (mul_le_mul_of_nonneg_left a (norm_nonneg _))

lemma V_bound (he : 0≤e) (hz : 0≤z) (ht : 0≤t) : ‖A.V e z t‖ ≤ A.N := by
  rw [V,N,norm_div,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_mul (A.p*(A.p-1))]
  refine add_le_add ((norm_add_le _ _).trans ?_) (mul_le_mul_of_nonneg_left
    (bnd he hz ht (by decide)) (norm_nonneg _))
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  exact add_le_add (bnd he hz ht (by decide))
    (mul_le_mul_of_nonneg_left (bnd he hz ht (by decide)) (by positivity))
end Early
end MWZ.Past
