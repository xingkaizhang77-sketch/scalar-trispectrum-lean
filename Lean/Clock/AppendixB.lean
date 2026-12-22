module
public import Clock.FiniteResponse
public import Clock.AppendixC

/-! External single-soft projection. The argument j is the signed
mass index: j=m gives the difference frequency, j=-m the sum.
The same physical background and soft propagator are used in both. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper.AppendixB
open InIn Bulk.SK

def graphs (α c l m j r t u : ℝ) : Bulk.Cutoffs → Bulk.Four :=
  if h : 0 < r ∧ 0 < t ∧ 0 < u ∧ j ≠ 0 then
    triangleIntegralsFinite l j r t u h.1 h.2.1 h.2.2.1 h.2.2.2
      (↑(1-c:ℝ)) (conj (χ α l m)/α)
  else 0

def branch (α c l m j r t u P : ℝ) : Reg := fun e a =>
  BD.bothLower α (1-c) l m (-j) e (a/P) (a⁻¹/P) *
    softAt (1/P) l (-j) (-1) *
    observation (fun w => Bulk.sum (graphs α c l m j r t u w)) e a

def coef (c l m j r t u : ℝ) : ℂ :=
  softResult (↑(1-c:ℝ)) (ix l) (Δ (-j)) (BD.g l m (-j))
    (Q (l-j) r t u) (abel (triangleLine l j r t u))

def kernels (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : Reg :=
  let K := k₁+k₂+k₃
  let f := fun j => branch α c l m j (k₁/K) (k₂/K) (k₃/K) (K/k₄)
  orientations (singleNorm α Λ k₁ k₂ k₃ k₄) fun e a => f m e a + f (-m) e a

def signal (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  let K := k₁+k₂+k₃
  let A := fun j => coef c l m j (k₁/K) (k₂/K) (k₃/K)
  α^2/(4*Λ^4*k₁^2*k₂^2*k₃^2*k₄^3) *
    (AppendixC.oscillatory (K/k₄) (l-m) (A m) + AppendixC.oscillatory (K/k₄) (l+m) (A (-m)))

variable {α Λ c l m j r t u P k₁ k₂ k₃ k₄ : ℝ}

theorem branch_eval (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m) (hj : j ≠ 0)
    (hy : (-j)^2=m^2) (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (branch α c l m j r t u P) (phasePower P l j * coef c l m j r t u) := by
  obtain ⟨hz,ht',hh,_⟩ := dictionary α l m (-j) ha hy
  have h : ReadsFour (graphs α c l m j r t u)
      (routed α c l m (-j) (Q (l-j) r t u) (abel (triangleLine l j r t u))) := by
    rw [graphs,dite_eq_left ⟨hr,ht,hu,hj⟩]
    exact read_triangle_integrals_finite hj hr ht hu hs ar at' au _ _ hh
  have k := ((AppendixC.soft_eval (c := c) (y := -j) ha hl hm hp).mul
    (sum_read h).2).scale (phasePower P l j)
  convert k using 1
  · funext e a
    rw [branch,soft_phase hp]
    ring
  · rw [coef,← soft_exact _ _ _ _ hz ht' hh,← diagrams_match α c _ _ _ ha hy]
    simp only [routed,Bulk.sum,Bulk.route,Bulk.move,Bulk.current,Bulk.pinch,
      Bulk.charged,Bulk.split,Bulk.source,Bulk.cubic,div_eq_mul_inv]
    ring

theorem finite (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (kernels α Λ c l m k₁ k₂ k₃ k₄) (signal α Λ c l m k₁ k₂ k₃ k₄) := by
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  have hp : 0 < (k₁+k₂+k₃)/k₄ := by positivity
  have h := (branch_eval (c := c) ha hl hm hm.ne' (neg_sq _) hp hr ht hu hs ar at' au).add
    (branch_eval ha hl hm (neg_ne_zero.mpr hm.ne') (by rw [neg_neg]) hp hr ht hu hs ar at' au
      (c := c))
  convert (h.add h.bar).scale ((singleNorm α Λ k₁ k₂ k₃ k₄:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,AppendixC.wave_re,AppendixC.wave_re,sub_neg_eq_add,
    single_norm _ _ _ _ _ _ hΛ h₁ h₂ h₃ h₄]
  simp only [signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring

end Clock.Paper.AppendixB
