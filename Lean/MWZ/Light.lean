module
public import MWZ.Integrals
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Light field in (2.12)–(2.14) and the two SK boundary values (3.5). -/
open Complex Clock
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Light

def u (k t : ℝ) := (1+ix k*t)*exp (-ix k*t) / Real.sqrt (2*k^3)
def du (k t : ℝ) := (k:ℂ)^2*t*exp (-ix k*t) / Real.sqrt (2*k^3)

lemma first (k t : ℝ) : HasDerivAt (u k) (du k t) t := by
  have f := (dreal t).const_mul (ix k)
  apply (((f.const_add 1).mul ((dreal t).const_mul (-ix k)).cexp).div_const
    (Real.sqrt (2*k^3):ℂ)).congr_deriv
  unfold du
  linear_combination -(t:ℂ)*exp (-ix k*t)/(Real.sqrt (2*k^3):ℂ)*phase_sq k

theorem eom (k t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (du k) (2/(t:ℂ)*du k t - (k:ℂ)^2*u k t) t := by
  apply ((((dreal t).const_mul ((k:ℂ)^2)).mul ((dreal t).const_mul (-ix k)).cexp).div_const
    (Real.sqrt (2*k^3):ℂ)).congr_deriv
  unfold du u
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

theorem wronskian (k t : ℝ) (hk : 0 < k) :
    u k t * conj (du k t) - du k t * conj (u k t) = I*(t:ℂ)^2 := by
  have hs : (Real.sqrt (2*k^3):ℂ)^2 = 2*(k:ℂ)^3 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2*k^3)
  have he : exp (-ix k*t) * conj (exp (-ix k*t)) = 1 := by
    rw [← exp_conj, ← exp_add]
    simp [ix]
  have h : (Real.sqrt (2*k^3):ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (2*k^3) ≠ 0 by positivity)
  simp only [du, u, map_div₀, map_mul, map_add, map_pow, conj_ofReal, map_one,
    show conj (ix k) = -ix k by simp [ix]]
  field_simp
  rw [hs]
  unfold ix at *
  simp only [neg_mul] at he
  linear_combination 2*I*(k:ℂ)^3*(t:ℂ)^2*he

def external (k : ℕ → ℝ) (t : ℝ) : Legs := fun i a =>
  if a then u (k i) 0 * conj (u (k i) t) else conj (u (k i) 0) * u (k i) t

def slope (k : ℕ → ℝ) (t : ℝ) (i : ℕ) (a : Bool) :=
  if a then u (k i) 0 * conj (du (k i) t) else conj (u (k i) 0) * du (k i) t

theorem external_deriv (k : ℕ → ℝ) (t : ℝ) (i : ℕ) (a : Bool) :
    HasDerivAt (fun s => external k s i a) (slope k t i a) t := by
  cases a
  · exact (first (k i) t).const_mul _
  · exact (first (k i) t).star.const_mul _

/-- Fourier-pair density of (2.9) in conformal time for a complex field
or a pair of opposite real-field momenta. m is the effective mass squared. -/
def free (k t : ℝ) (m H J D E : ℂ) :=
  (E*D - ((k:ℂ)^2 + m/(t:ℂ)^2)*J*H)/(t:ℂ)^2

theorem free_eom (k t : ℝ) (ht : t ≠ 0) (m H J E a : ℂ) (v : ℝ → ℂ)
    (hv : HasDerivAt v a t) :
    (deriv (fun s : ℝ => deriv (fun e => free k s m H J (v s) e) E) t =
      deriv (fun j => free k t m H j (v t) E) J) ↔
    a - 2/(t:ℂ)*v t + ((k:ℂ)^2 + m/(t:ℂ)^2)*H = 0 := by
  have mom (s : ℝ) : deriv (fun e => free k s m H J (v s) e) E = v s/(s:ℂ)^2 := by
    exact ((((hasDerivAt_id' E).mul_const (v s)).sub_const
      (((k:ℂ)^2 + m/(s:ℂ)^2)*J*H)).div_const ((s:ℂ)^2)).deriv.trans (by ring)
  have force : deriv (fun j => free k t m H j (v t) E) J =
      -((k:ℂ)^2 + m/(t:ℂ)^2)*H/(t:ℂ)^2 :=
    (((((hasDerivAt_id' J).const_mul ((k:ℂ)^2 + m/(t:ℂ)^2)).mul_const H).const_sub
       (E*v t)).div_const ((t:ℂ)^2)).deriv.trans (by ring)
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  simp_rw [mom]
  erw [force, (hv.div ((dreal t).pow 2) (pow_ne_zero _ ht')).deriv]
  simp only [Pi.pow_apply]
  field_simp
  constructor <;> intro e <;> linear_combination e

end MWZ.Light
