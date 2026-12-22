module
public import MWZ.Light
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Fourier pair in the free part (2.9). We project the quadratic
density onto spatial momentum zero by the normalized average over one
period of θ = k · x, for a nonzero momentum. Opposite coefficients of a
real field are complexified independently for variation. In the massive
complex field the conjugate coefficient is carried by the opposite plane
wave. No interchange of continuous Fourier integrals is used. -/
open Complex Clock MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Light
namespace Fourier

def scale (t : ℝ) := -1/t
def metric (t : ℝ) (i : Fin 4) := if i = 0 then -(scale t)^2 else (scale t)^2
def volumeFactor (t : ℝ) := Real.sqrt (-(∏ i, metric t i))

lemma conformal (t : ℝ) (_ht : t < 0) :
    volumeFactor t = 1/t^4 ∧ (metric t 0)⁻¹ = -t^2 ∧
      ∀ i : Fin 3, (metric t i.succ)⁻¹ = t^2 := by
  have h : -(∏ i, metric t i) = ((scale t)^4)^2 := by
    simp [Fin.prod_univ_succ, metric]
    ring
  rw [volumeFactor,h,Real.sqrt_sq (by positivity)]
  simp [metric,scale]
  field_simp
  simp

/-- The argument θ is advanced by pᵢ h for displacement h in direction i. -/
def plane (A B : ℂ) (θ : ℝ) := A * exp (I*θ) + B * exp (-I*θ)
def spatial (k : ℝ) (A B : ℂ) (θ : ℝ) :=
  deriv (fun h : ℝ => plane A B (θ+k*h)) 0

lemma spatial_eq (k : ℝ) (A B : ℂ) (θ : ℝ) :
    spatial k A B θ = plane (ix k*A) (-ix k*B) θ := by
  have h := ((dreal 0).const_mul (k:ℂ)).const_add (θ:ℂ)
  have e := (((h.const_mul I).cexp.const_mul A).add
    ((h.const_mul (-I)).cexp.const_mul B)).deriv
  simp only [spatial,plane,ofReal_add,ofReal_mul]
  erw [e]
  simp [ix]
  ring

/-- Conformal time changes the Fourier coefficients at fixed comoving phase. -/
lemma temporal {A B : Wave} {D E : ℂ} {t : ℝ} (θ : ℝ)
    (h : HasDerivAt A D t) (j : HasDerivAt B E t) :
    HasDerivAt (fun s => plane (A s) (B s) θ) (plane D E θ) t :=
  (h.mul_const (exp (I*θ))).add (j.mul_const (exp (-I*θ)))

lemma opposite_plane (A : ℂ) (θ : ℝ) : conj (plane A 0 θ) = plane 0 (conj A) θ := by
  simp [plane,← exp_conj]

lemma real_plane (A : ℂ) (θ : ℝ) : conj (plane A (conj A) θ) = plane A (conj A) θ := by
  simp [plane,← exp_conj]
  ring

def average (F : Wave) := (∫ θ in (0:ℝ)..(2*Real.pi), F θ) / ↑(2*Real.pi:ℝ)

/-- A phase average is the average along the momentum direction over
one comoving wavelength. The zero mode has no such period. -/
lemma spatial_average (F : Wave) {k : ℝ} (hk : 0 < k) :
    (∫ x in (0:ℝ)..(2*Real.pi/k), F (k*x)) / ↑(2*Real.pi/k:ℝ) = average F := by
  rw [intervalIntegral.integral_comp_mul_left F hk.ne',mul_zero,mul_div_cancel₀ _ hk.ne',
    real_smul,ofReal_inv,ofReal_div,average]
  have h := ofReal_ne_zero.mpr hk.ne'
  field_simp

lemma orthogonal (A B C D : ℂ) :
    average (fun θ => plane A B θ * plane C D θ) = A*D+B*C := by
  let T := 2*Real.pi
  have u : exp (2*I*T) = 1 := by
    rw [show 2*I*T = 2*Real.pi*I + 2*Real.pi*I by unfold T; push_cast; ring,
      exp_add,exp_two_pi_mul_I,one_mul]
  have v : exp (-(2*I)*T) = 1 := by rw [neg_mul,exp_neg,u,inv_one]
  let R : Wave := fun θ => A*C*exp (2*I*θ)
  let L : Wave := fun θ => B*D*exp (-(2*I)*θ)
  have i : IntervalIntegrable R volume 0 T :=
    (show Continuous R by unfold R; fun_prop).intervalIntegrable _ _
  have j : IntervalIntegrable L volume 0 T :=
    (show Continuous L by unfold L; fun_prop).intervalIntegrable _ _
  have e : (fun θ => plane A B θ * plane C D θ) = fun θ => R θ + L θ + (A*D+B*C) := by
    funext θ
    have he : exp (I*θ)*exp (-I*θ) = 1 := by rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
    unfold R L plane
    rw [show 2*I*θ = I*θ + I*θ by ring,show -(2*I)*θ = -I*θ + -I*θ by ring,
      exp_add,exp_add]
    linear_combination (A*D+B*C)*he
  rw [e,average,intervalIntegral.integral_add (i.add j) intervalIntegrable_const,
    intervalIntegral.integral_add i j,intervalIntegral.integral_const,real_smul]
  unfold R L
  have hn : 2*I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hn, integral_exp_mul_complex (neg_ne_zero.mpr hn)]
  change (_ * ((exp (2*I*T) - _) / _) + _ * ((exp (-(2*I)*T) - _) / _) + _) / _ = _
  rw [u,v]
  simp only [ofReal_zero,mul_zero,exp_zero,sub_self,zero_div,mul_zero,zero_add,sub_zero]
  exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (show (2:ℝ)*Real.pi ≠ 0 by positivity))

private lemma avg_sub (F G : Wave) (hf : Continuous F) (hg : Continuous G) :
    average (fun θ => F θ - G θ) = average F - average G := by
  simp only [average,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),sub_div]

private lemma avg_mul (b : ℂ) (F : Wave) :
    average (fun θ => b * F θ) = b*average F := by
  rw [average,intervalIntegral.integral_const_mul,average,mul_div_assoc]

private lemma avg_sum (F : Fin 3 → Wave) (h : ∀ i, Continuous (F i)) :
    average (fun θ => ∑ i, F i θ) = ∑ i, average (F i) := by
  simp only [average,intervalIntegral.integral_finsetSum (f := F)
    (fun i _ => (h i).intervalIntegrable _ _),Finset.sum_div]

/-- Spatially averaged bilinear −√(−g) gᵃᵇ∂ₐJ∂ᵦH. Subscripts label
the two Fourier coefficients of each slot, first +k then −k. -/
def kinetic (p : Fin 3 → ℝ) (t : ℝ) (J₁ J₂ H₁ H₂ E₁ E₂ D₁ D₂ : ℂ) :=
  average fun θ => (volumeFactor t:ℂ) *
    ((-↑((metric t 0)⁻¹) : ℂ) * (plane E₁ E₂ θ * plane D₁ D₂ θ) -
      ∑ i : Fin 3, (↑((metric t i.succ)⁻¹):ℂ) *
        (spatial (p i) J₁ J₂ θ * spatial (p i) H₁ H₂ θ))

lemma kinetic_eq (p : Fin 3 → ℝ) (t : ℝ) (J₁ J₂ H₁ H₂ E₁ E₂ D₁ D₂ : ℂ) (ht : t < 0) :
    kinetic p t J₁ J₂ H₁ H₂ E₁ E₂ D₁ D₂ =
      (E₁*D₂+E₂*D₁ - (∑ i, (p i:ℂ)^2)*(J₁*H₂+J₂*H₁))/(t:ℂ)^2 := by
  obtain ⟨u,v,w⟩ := conformal t ht
  let g := fun i : Fin 3 => fun θ : ℝ => (↑((metric t i.succ)⁻¹):ℂ) *
        (spatial (p i) J₁ J₂ θ * spatial (p i) H₁ H₂ θ)
  have hg (i : Fin 3) : Continuous (g i) := by
    simp only [g,spatial_eq,plane]
    fun_prop
  rw [kinetic,avg_mul,avg_sub _ _ (by unfold plane; fun_prop)
    (continuous_finsetSum _ (fun i _ => hg i)),avg_sum g hg,avg_mul,orthogonal]
  have e (i : Fin 3) : average (g i) =
      (t:ℂ)^2 * ((p i:ℂ)^2*(J₁*H₂+J₂*H₁)) := by
    simp only [g,spatial_eq,w,ofReal_pow,avg_mul,orthogonal]
    linear_combination -(t:ℂ)^2*(J₁*H₂+J₂*H₁)*phase_sq (p i)
  simp only [e,u,v,ofReal_div,ofReal_one,ofReal_neg,ofReal_pow,neg_neg,← Finset.mul_sum,
    ← Finset.sum_mul]
  have hn := ofReal_ne_zero.mpr ht.ne
  field_simp

/-- The scalar k labels a representative on the first spatial axis. -/
def axis (k : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then k else 0

lemma axis_sq (k : ℝ) : (∑ i, (axis k i:ℂ)^2) = (k:ℂ)^2 := by
  simp [axis,Fin.sum_univ_succ]

end Fourier
open Fourier

/-- The massless pair is the real field ξ. Its two opposite momenta occur
in the same field. In the complex pair H and J occupy distinct fields.
The mass argument denotes M_eff². -/
def fourier (k t : ℝ) (m H J D E : ℂ) :=
  if m = 0 then kinetic (axis k) t H J H J D E D E / 2 else
    kinetic (axis k) t 0 J H 0 0 E D 0 -
      (volumeFactor t:ℂ) * m * average (fun θ => plane 0 J θ * plane H 0 θ)

lemma fourier_eq (k t : ℝ) (m H J D E : ℂ) (ht : t < 0) :
    fourier k t m H J D E = free k t m H J D E := by
  rw [fourier]
  split
  · rename_i h
    rw [kinetic_eq _ _ _ _ _ _ _ _ _ _ ht,axis_sq,free,h]
    ring
  · rw [kinetic_eq _ _ _ _ _ _ _ _ _ _ ht,axis_sq,orthogonal,(conformal t ht).1,free]
    push_cast
    ring

theorem momentum (k t : ℝ) (m H J D E : ℂ) (ht : t < 0) :
    deriv (fun e => fourier k t m H J D e) E = D/(t:ℂ)^2 := by
  simp only [fourier_eq k t _ _ _ _ _ ht,free]
  exact ((((hasDerivAt_id' E).mul_const D).sub_const
      (((k:ℂ)^2 + m/(t:ℂ)^2)*J*H)).div_const ((t:ℂ)^2)).deriv.trans (by ring)

end MWZ.Light
