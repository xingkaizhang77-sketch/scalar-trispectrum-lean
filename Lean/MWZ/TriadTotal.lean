module
public import MWZ.TriadResults
public import Clock.FiniteMatch
/-! Both signed frequencies at finite mass, no inequality between λ and μ.
The hard kernels and their normalization follow the Appendix B routing. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Window

def oriented (p : Model) (j r t u P : ℝ) : InIn.Reg := fun e a =>
  softAt (1/P) p.l (-j) (-1) * observation (measured p j r t u) e a

def kernels (p : Model) (k₁ k₂ k₃ k₄ : ℝ) : InIn.Reg :=
  let K := k₁+k₂+k₃
  let f := fun j => oriented p j (k₁/K) (k₂/K) (k₃/K) (K/k₄)
  orientations (singleNorm p.α p.Λ k₁ k₂ k₃ k₄) fun e a => f p.m e a + f (-p.m) e a

variable {p : Model} {U : Bool → Wave} {j r t u P k₁ k₂ k₃ k₄ : ℝ}
lemma branch_eval (h : External.Physical p U) (ha : p.α ≠ 0) (hj : j ≠ 0)
    (hv : (-j)^2=p.m^2) (hp : 0<P) (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (oriented p j r t u P) (phasePower P p.l j * AppendixB.coef p.c p.l p.m j r t u) := by
  unfold oriented
  rw [soft_phase hp]
  exact (result h ha hj hv hr ht hu hs ar at' au).2.scale _

theorem finite (ha : p.α ≠ 0) (hl : 0<p.l)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (kernels p k₁ k₂ k₃ k₄)
      (TeX.singleFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄) := by
  have hm : 0<p.m := Action.mu_pos p.principal
  obtain ⟨U,hU⟩ := External.produce p hl
  rw [← FiniteMatch.single_eq,← AppendixB.signal_eq hm h₁ h₂ h₃ ar at' au]
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  have hp : 0 < (k₁+k₂+k₃)/k₄ := by positivity
  have h := (branch_eval hU ha hm.ne' (neg_sq _) hp hr ht hu hs ar at' au).add
    (branch_eval hU ha (neg_ne_zero.mpr hm.ne') (by rw [neg_neg]) hp hr ht hu hs ar at' au)
  convert (h.add h.bar).scale ((singleNorm p.α p.Λ k₁ k₂ k₃ k₄:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,AppendixC.wave_re,AppendixC.wave_re,sub_neg_eq_add,
    single_norm _ _ _ _ _ _ p.scale_pos h₁ h₂ h₃ h₄]
  simp only [AppendixB.signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring

theorem paper (ha : p.α ≠ 0) (hl : 0<p.l)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (kernels p k₁ k₂ k₃ k₄)
      (TeX.singleFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄) ∧
    ∀ v : ℝ, v^2=p.m^2 →
      (∀ k, BD.Schlafli.mode k v = BD.Schlafli.mode k p.m) ∧
      ∀ b t, t<0 → Triad.source p v b t = Triad.factor p v * Bulk.power (Δ v) t := by
  refine ⟨finite ha hl h₁ h₂ h₃ h₄ ar at' au,?_⟩
  obtain ⟨U,hU⟩ := External.produce p hl
  exact fun _ hv => ⟨same_mass hv,fun b _ ht => source_eq hU ha hv b ht⟩
end MWZ.Triad
