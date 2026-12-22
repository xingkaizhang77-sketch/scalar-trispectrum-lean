module
public import Clock.ExternalLimit
public import Clock.HardQuadrature
public import Clock.ComponentRates
public import Clock.Curvature
public import Clock.Shapes

/-! Evaluate the projected signals before taking the large-parameter
limit. The single-soft formula here has no unevaluated Abel value:
its only remaining integrals have compact real intervals. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn Bulk.SK

namespace AppendixB
def amplitude (c l m j r t u : ℝ) : ℂ :=
  let z := Δ (-j)
  let d := 1-(c:ℂ)
  let q := Q (l-j) r t u
  let h := triangleQuadrature l j r t u
  (c:ℂ)^2 * BD.g l m (-j) *
    (q+d*((4+3*ix l/z)*q-z*h)+d^2*(4*(l:ℂ)^2/(z*(z-ix l))*q-(l:ℂ)^2/z*h))

def formula (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  let K := k₁+k₂+k₃
  let A := fun j => amplitude c l m j (k₁/K) (k₂/K) (k₃/K)
  α^2/(4*Λ^4*(k₁*k₂*k₃)^2*k₄^3) *
    (AppendixC.oscillatory (K/k₄) (l-m) (A m) + AppendixC.oscillatory (K/k₄) (l+m) (A (-m)))

variable {α Λ c l m j r t u k₁ k₂ k₃ k₄ : ℝ}

theorem coef_eq (hj : j ≠ 0) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    coef c l m j r t u = amplitude c l m j r t u := by
  rw [coef,triangleLine_quadrature l hj hr ht hu hs ar at' au]
  have sq : ix l ^2 = -(l:ℂ)^2 := by simp [ix,mul_pow]
  simp only [softResult,amplitude,ofReal_sub,ofReal_one,sub_sub_cancel,sq]
  ring

theorem signal_eq (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    signal α Λ c l m k₁ k₂ k₃ k₄ = formula α Λ c l m k₁ k₂ k₃ k₄ := by
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  simp only [signal,formula,coef_eq hm.ne' hr ht hu hs ar at' au,
    coef_eq (neg_ne_zero.mpr hm.ne') hr ht hu hs ar at' au,mul_pow,mul_assoc]

theorem quadrature (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (kernels α Λ c l m k₁ k₂ k₃ k₄) (formula α Λ c l m k₁ k₂ k₃ k₄) := by
  rw [← signal_eq hm h₁ h₂ h₃ ar at' au]
  exact finite ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au

end AppendixB

/-- Replace the input integral by a second calculation with the same
finite-parameter value. The limit is taken only after that identification. -/
theorem Tracks.transfer {p : ℕ} {F G : ℝ → Reg} {A target : ℝ → ℝ} (h : Tracks p F target)
    (f : ∀ n : ℝ, 0 < n → Evaluates (F n) (A n))
    (g : ∀ n : ℝ, 0 < n → Evaluates (G n) (A n)) : Tracks p G target := by
  obtain ⟨B,b,k⟩ := h
  refine ⟨A,g,k.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ofReal_injective (Paper.unique (b n hn) (f n hn))]

theorem collapsed_leading {α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ}
    (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Tracks 1 (fun n => AppendixA.integral α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks)
      (fun n => TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄)) := by
  refine ⟨fun n => AppendixA.signal α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks,
    fun n hn => AppendixA.finite _ _ _ _ _ _ _ _ _ _ ha hΛ
      (mul_pos hn (hm.trans hl)) (mul_pos hn hm) h₁ h₂ h₃ h₄ hs,?_⟩
  simpa only [pow_one] using AppendixA.leading α Λ c l m k₁ k₂ k₃ k₄ ks hΛ hm hl h₁ h₂ h₃ h₄ hs
end Clock.Paper
