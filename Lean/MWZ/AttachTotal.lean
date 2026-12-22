module
public import MWZ.AttachShape
public import Clock.FiniteMatch
/-! Both signed frequencies at finite mass, no inequality between λ and μ.
The hard kernels and their normalization follow the Appendix B routing. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External

def oriented (p : Model) (B₀ : ℂ) (K : Mom) (j r t u P : ℝ) : InIn.Reg := fun e a =>
  softAt (1/P) p.l (-j) (-1) * observation (group p B₀ K j r t u) e a

def kernels (p : Model) (B₀ : ℂ) (K : Mom) (k₁ k₂ k₃ k₄ : ℝ) : InIn.Reg :=
  let S := k₁+k₂+k₃
  let f := fun j => oriented p B₀ K j (k₁/S) (k₂/S) (k₃/S) (S/k₄)
  orientations (singleNorm p.α p.Λ k₁ k₂ k₃ k₄) fun e a => f p.m e a + f (-p.m) e a

variable {p : Model} {U : Bool → Wave} {j r t u P k₁ k₂ k₃ k₄ : ℝ}
variable {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} (he : EOM p g pot f u₀)
include he
lemma branch_eval (k : Triplet K r t u) (h : External.Physical p U) (ha : p.α ≠ 0) (hj : j ≠ 0)
    (hv : (-j)^2=p.m^2) (hp : 0<P) 
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (oriented p (f 0) K j r t u P) (phasePower P p.l j * AppendixB.coef p.c p.l p.m j r t u) := by
  unfold oriented
  rw [soft_phase hp]
  exact (result he h ha hv k hj hs ar at' au).2.scale _

theorem finite (k : Triplet K (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃))) (ha : p.α ≠ 0) (hl : 0<p.l)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (kernels p (f 0) K k₁ k₂ k₃ k₄)
      (TeX.singleFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄) := by
  have hm : 0<p.m := Action.mu_pos p.principal
  obtain ⟨U,hU⟩ := External.produce p hl
  rw [← FiniteMatch.single_eq,← AppendixB.signal_eq hm h₁ h₂ h₃ ar at' au]
  obtain ⟨_,_,_,hs⟩ := hard_ratios h₁ h₂ h₃
  have hp : 0 < (k₁+k₂+k₃)/k₄ := by positivity
  have h := (branch_eval he k hU ha hm.ne' (neg_sq _) hp hs ar at' au).add
    (branch_eval he k hU ha (neg_ne_zero.mpr hm.ne') (by rw [neg_neg]) hp hs ar at' au)
  convert (h.add h.bar).scale ((singleNorm p.α p.Λ k₁ k₂ k₃ k₄:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,AppendixC.wave_re,AppendixC.wave_re,sub_neg_eq_add,
    single_norm _ _ _ _ _ _ p.scale_pos h₁ h₂ h₃ h₄]
  simp only [AppendixB.signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring


omit he in
theorem from_action (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α ≠ 0)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    ∃ f v : Wave, EOM p g pot f v ∧
      (∀ t, Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric t) f) ∧
      inventory ∧ reversals p (f 0) ∧
      (∃ K, Triplet K (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃)) ∧ K 0+K 1+K 2=0) ∧
      ∀ K, Triplet K (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃)) →
        Evaluates (kernels p (f 0) K k₁ k₂ k₃ k₄)
          (TeX.singleFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄) := by
  obtain ⟨f,v,hf⟩ := Action.bounded_solution p.α pot hg p.scale_pos p.principal
  have h : EOM p g pot f v := ⟨hg,hf⟩
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  exact ⟨f,v,h,at_metric h,counts,charges h,realize hr ht hu hs ar at' au,
    fun _ k => finite h k ha hl h₁ h₂ h₃ h₄ ar at' au⟩
end MWZ.Attach
