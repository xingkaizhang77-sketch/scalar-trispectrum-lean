module
public import Clock.AppendixA

/-! Read the two complex local powers separately before restoring their
phases and adding the conjugate. The ordered part uses a common physical
time window, the rectangular part the finite parts of InIn.inin. -/
open Complex Filter MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

/-- The two nonlocal products have identical greater and lesser weights. -/
def offDiagonal (p q : End) (R : ℝ) : Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹, contour p q R 1 1 e x y) +
    subtractions p q 1 1 e r

lemma offDiagonal_eq (p q : End) (R : ℝ) :
    offDiagonal p q R = inin p q R 1 1 := by
  funext e r
  simp [offDiagonal,inin,commutator]

def orderedTail (p : End) (j : ℕ) (a b h : ℝ) : Reg := fun e r =>
  tested p j a b h e r / (detect (j+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w)))

lemma split_at (p : End) (j : ℕ) (a b R e : ℝ) {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hs : r < 1) :
    oriented p j a b h e r = inin p p R a b e r + orderedTail p j a b h e r := by
  simp only [oriented,add_div,inin_eq _ _ _ _ _ _ _ hr hs,orderedTail]
  simp_rw [mul_comm _ (channel p p a b e r)]
  exact congrArg (· + _) (calibration (j+5) (-p.w) (channel p p a b e r) hh)

/-- For every h>0 first remove the time window and the Abel regulator.
Then take the limit of the normalized dilation test. -/
def EvaluatesOrdered (K : ℝ → Reg) (z : ℂ) : Prop :=
  ∃ F : Wave, (∀ h : ℝ, 0 < h → Evaluates (K h) (F h)) ∧ Tendsto F (𝓝[>] 0) (𝓝 z)

theorem orderedTail_zero (p : End) (j : ℕ) (a b : ℝ) :
    EvaluatesOrdered (orderedTail p j a b) 0 := by
  obtain ⟨G,he,hg⟩ := readout_zero p j a b (-p.w)
  refine ⟨amplitude (j+5) (-p.w) G,?_,hg⟩
  intro h hh
  unfold orderedTail
  simp only [amplitude,div_eq_inv_mul]
  exact (he h hh).scale _

/-- Both diagonal terms use the physical commutator integral.
No real or cosine projection is made on either term. -/
def exchange (p q : End) (l m L : ℝ) (X : ℂ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let a := normSq (BD.late m)
  let b := normSq (BD.late (-m))
  let z := conj (BD.late (-m))*BD.late m*X
  let T := cis ((l-m)*L)*oriented p j a b h e r +
    cis ((l+m)*L)*oriented q j b a h e r +
    (cis (l*L)*z)*offDiagonal q p (Real.exp L) e r +
    (cis (l*L)*conj z)*offDiagonal p q (Real.exp L) e r
  T + conj T

theorem transfer (p q : End) (l m L : ℝ) (X : ℂ) (j : ℕ) (B z : ℂ)
    (t : Evaluates (fun e r => B * BD.exchangeEnds p q l m L X e r) z) :
    EvaluatesOrdered (fun h e r => B * exchange p q l m L X j h e r) z := by
  let a := normSq (BD.late m)
  let b := normSq (BD.late (-m))
  obtain ⟨P,hP,tP⟩ := orderedTail_zero p j a b
  obtain ⟨Q,hQ,tQ⟩ := orderedTail_zero q j b a
  let E := fun h => cis ((l-m)*L)*P h + cis ((l+m)*L)*Q h
  refine ⟨fun h => z+B*(E h+conj (E h)),?_,?_⟩
  · intro h hh
    have u := ((hP h hh).scale (cis ((l-m)*L))).add ((hQ h hh).scale (cis ((l+m)*L)))
    apply (t.add ((u.add u.bar).scale B)).congr
    intro e r hr hs
    simp only [exchange,BD.exchangeEnds,offDiagonal_eq,
      split_at p j _ _ (Real.exp L) _ hh hr hs,split_at q j _ _ (Real.exp L) _ hh hr hs,
      a,b,map_add,map_mul]
    ring
  · have tE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      simpa [E] using ((tP.const_mul (cis ((l-m)*L))).add (tQ.const_mul (cis ((l+m)*L))))
    have tC : Tendsto (fun h => conj (E h)) (𝓝[>] 0) (𝓝 (conj (0:ℂ))) :=
      (continuous_star.continuousAt.tendsto.comp tE)
    simpa using (((tE.add tC).const_mul B).const_add z)

end Clock.InIn.Ordered

namespace Clock.AppendixA
open InIn

/-- Four-component input. h varies only in the extraction of the
two local coefficients. The physical momentum phases remain fixed. -/
def orderedIntegral (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let K := k₁+k₂
  let L := k₃+k₄
  ↑(legs α Λ k₁ k₂ k₃ k₄) * Ordered.exchange
    (endFromGraphs α c l m (-m)) (endFromGraphs α c l m m)
    l m |Real.log (L/K)| (mixedPower m K L ks) j h e r

end Clock.AppendixA
