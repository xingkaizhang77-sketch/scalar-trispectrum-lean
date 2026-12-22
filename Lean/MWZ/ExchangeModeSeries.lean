module
public import MWZ.ExchangeModeOscillator

/-! Exact forced equation of each coefficient in the asymptotic expansion. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel
variable {s z D : ℂ} {x : ℝ} {n : ℕ} {U V L G F B : Wave}

def basis (s z : ℂ) (x : ℝ) := exp (s*x) * Bulk.power z x
def residue (D z : ℂ) := z*(z-3)+D*(3-D)
def response (s z : ℂ) := 2*s*(z-1)
def derivBasis (s z : ℂ) (x : ℝ) := (s+z/x)*basis s z x
def forcing (s z D : ℂ) (x : ℝ) :=
  (residue D z + response s z * x) * basis s z x

lemma basis_d (s z : ℂ) (hx : x<0) : HasDerivAt (basis s z) (derivBasis s z x) x := by
  apply ((((dreal x).const_mul s).cexp).mul (power_deriv z x hx)).congr_deriv
  simp only [derivBasis,basis]
  ring

lemma basis_eq (h : s^2 = -1) (z D : ℂ) :
    Equation 1 D (basis s z) (derivBasis s z) (forcing s z D) := by
  refine ⟨fun _ => basis_d s z,?_⟩
  intro t ht
  have q := ofReal_ne_zero.mpr ht.ne
  apply (((((hasDerivAt_const t z).div (dreal t) q).const_add s)).mul (basis_d s z ht)).congr_deriv
  simp only [derivBasis,forcing,potential,residue,response,one_mul,Pi.div_apply]
  field_simp
  linear_combination basis s z t*(t:ℂ)^2*h

lemma scaled (h : Equation 1 D U V F) (C : ℂ) :
    Equation 1 D (fun t => C*U t) (fun t => C*V t) (fun t => C*F t) := by
  refine ⟨fun t ht => (h.first t ht).const_mul C,?_⟩
  intro t ht
  apply ((h.second t ht).const_mul C).congr_deriv
  ring

lemma sum (h : Equation 1 D U V F) (k : Equation 1 D L G B) :
    Equation 1 D (fun t => U t + L t) (fun t => V t + G t) (fun t => F t + B t) := by
  refine ⟨fun t ht => (h.first t ht).add (k.first t ht),?_⟩
  intro t ht
  apply ((h.second t ht).add (k.second t ht)).congr_deriv
  ring

lemma basis_decay (hs : s.re = 0) (hz : z.re = -(n:ℝ)) : Decay n (basis s z) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [basis,Bulk.power,norm_mul,norm_exp,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),hz,
    Real.rpow_neg (neg_pos.mpr ht).le,Real.rpow_natCast]
  simp [hs,abs_of_neg ht]

lemma basis_next (s z : ℂ) (hx : x<0) : (x:ℂ)*basis s (z-1) x = -basis s z x := by
  have d := ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'
  have m := ofReal_ne_zero.mpr hx.ne
  rw [basis,basis,Bulk.power,Bulk.power,cpow_sub _ _ d,cpow_one,ofReal_neg]
  field_simp

lemma basis_down (s z : ℂ) (n : ℕ) (hx : x<0) :
    basis s (z-n) x = basis s z x / (-(x:ℂ))^n := by
  have d := ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'
  rw [basis,basis,Bulk.power,Bulk.power,cpow_sub _ _ d,cpow_natCast,ofReal_neg]
  ring

lemma basis_zero (s : ℂ) (x : ℝ) : basis s 0 x = exp (s*x) := by simp [basis,Bulk.power]
lemma basis_one (s : ℂ) (x : ℝ) : basis s 1 x = -(exp (s*x)*x) := by simp [basis,Bulk.power]

end MWZ.ExchangeMode
