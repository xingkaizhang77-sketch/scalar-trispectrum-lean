module
public import MWZ.WindowApply
public import Clock.CollapsedEndpoints
public import Clock.UniformSoft
public import Clock.InIn

/-! Separate the finite-part convention from cancellations that actually
hold for the projected contour. Instantiate the existing hard and soft
mixing estimates with the finite-window parameters. -/
open Clock Clock.Bulk Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Endpoints
open Clock.InIn

def projected (p q : End) (R a b : ℝ) : InIn.Reg := fun e r =>
  ∫ x in r..r⁻¹, ∫ y in r..r⁻¹,
    contour p q R a b e x y - commutator p q R a b e x y

/-- No assumption of cancellation for a ≠ b. This is precisely the
finite-part prescription, with its edge written out. -/
theorem finite_part (p q : End) (R a b : ℝ) :
    Evaluates (fun e r => projected p q R a b e r +
      ((a:ℂ)-b)*(p.u*((r:ℂ)^s p.w / s p.w)) *
      (conj (∫ y in r..r⁻¹, q.k I e y) - conj (∫ y in r..r⁻¹, q.k (-I) e y)))
      (InIn.weight p.w q.w a b * (p.coeff * conj q.coeff)) := by
  apply (channel_eval p q a b).congr
  intro e r hr hs
  rw [← inin_eq p q R a b e r hr hs]
  simp only [inin,subtractions,projected,End.ct,sub_mul]

/-- Equal Wightman weights, including both nonlocal components of the
collapsed limit: the SK combination has neither an edge subtraction
nor a commutator correction. The stated iterated limit exists. -/
theorem balanced (p q : End) (R a : ℝ) :
    Evaluates (fun e r => ∫ x in r..r⁻¹, ∫ y in r..r⁻¹, contour p q R a a e x y)
      (InIn.weight p.w q.w a a * (p.coeff * conj q.coeff)) := by
  simpa [projected,InIn.commutator] using finite_part p q R a a

open SK
/-- Both hard insertions use the shared late endpoint. No large
parameter assumption is needed. -/
theorem hard (p : Window.Model) (r : ℝ) (hr : 0 < r) :
    let V := BD.Schlafli.vacuum hr (Action.mu_pos p.principal).ne'
    let d : ℂ := ↑(1-p.c : ℝ)
    let h := conj p.BG / p.α
    Reads (fun t => -Bulk.cubic d p.l *
      (CommonLate.commonBare p.l V t + CommonLate.commonBare p.l V t))
      (Clock.M d (ix p.l) (Δ p.m) * PairFlux.contact (p.l+p.m) r) ∧
    Reads (fun t => -Bulk.cubic d p.l *
      (CommonLate.commonDerivative p.l V d h t + CommonLate.commonDerivative p.l V d h t))
      (Clock.N d (ix p.l) (Δ p.m) h * PairFlux.contact (p.l+p.m) r) := by
  intro V d h
  exact ⟨CommonLate.read_common_M _ V (Action.mu_pos p.principal).ne' _,
    CommonLate.read_common_N _ V (Action.mu_pos p.principal).ne' _ _⟩

/-- The two signed powers, without a choice of the larger frequency. -/
theorem hard_both (p : Window.Model) (ha : p.α ≠ 0) :
    ∀ y : ℝ, y = p.m ∨ y = -p.m →
      ReadsFour (AppendixA.pairGraphs p.α p.c p.l y)
        (Bulk.scale (PairFlux.contact (p.l+y) (1/2)) (Paper.rules p.α p.c p.l p.m y)) := by
  intro y hy
  apply AppendixA.readPair _ _ _ _ _ ha (Action.mu_pos p.principal)
  rcases hy with rfl|rfl
  · rfl
  · exact neg_sq p.m

open SoftRetarded
/-- Both frequencies of the normalized soft mixing. Keeping the outer
regulators fixed is a corollary of the quantitative joint bound. -/
theorem soft (p : Window.Model) (hl : 0 < p.l) :
    ∃ P Q : Wave, RegulatedLines p.l p.m p.c P Q ∧
      reads 1 p.l p.m p.c (BD.g p.l p.m) P ∧ reads 1 p.l p.m p.c (BD.g p.l p.m) Q ∧
      Joint p.l p.m p.c P Q ∧
      ∀ x y z e b : ℝ, 0 < e → b < 0 →
        Tendsto (fun k => pairError p.l p.m p.c P Q x y k e b) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun k => tripleError p.l p.m p.c P Q x y z k e b) (𝓝[>] 0) (𝓝 0) := by
  have h := Paper.uniform_soft p.c p.l p.m (Action.mu_pos p.principal) hl 1 zero_lt_one
  simp only [one_mul] at h
  obtain ⟨P,Q,_,reg,u,v,_,_,_,_,j⟩ := h
  refine ⟨P,Q,reg,u,v,j,?_⟩
  intro x y z e b he hb
  refine j x y z id (fun _ => e) (fun _ => b)
    (by filter_upwards [self_mem_nhdsWithin] with k hk using ⟨hk,he,hb⟩) ?_
  have lim := (Real.continuous_sqrt.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using lim.mul_const (regulatorLoss e b)
end MWZ.Endpoints
