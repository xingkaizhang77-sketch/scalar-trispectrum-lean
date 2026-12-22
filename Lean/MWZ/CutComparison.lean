module
public import MWZ.CutPast
/-! Prove the equivalence that remains to be checked in any signal
extraction. The criterion applies to a linear test before limits.
It does not assume that the extra terms are analytic. -/
open Filter Clock Clock.Bulk Clock.InIn MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late

theorem compare (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (j : ℕ) (ha : p.α ≠ 0) {d D ks : ℝ} (hd : 0 < d)
    (X : MWZ.Late.Legs) (band : HardBand d D (mom X.p X.q X.r X.s))
    (equal : equalPairs X) (mass : mag (X.p + X.q) = ks) (hs : 0 < ks) :
    let C := Ray.clockIntegral p ks (mag X.q) (mag X.s) j
    (∀ w : Cutoffs, w.a ≤ w.b → ∀ h e r : ℝ, 0 < r → r < 1 →
      contracted4 w p p.BG X = C h e r + remainder p X ks e r j h w +
        residual p (mom X.p X.q X.r X.s) ks w) ∧
    Ordered.EvaluatesOrdered C
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag X.q) (mag X.q) (mag X.s) (mag X.s) ks) := by
  obtain ⟨_,f,v,A,_,_,_⟩ := certificate p g pot hg
  exact ⟨fun w hw h e r hr hu => full_identity e j h hd band equal mass hs hr hu A hw,
    Ray.clock_finite p (hd.trans_le (band 1 (by decide)).1)
      (hd.trans_le (band 3 (by decide)).1) hs ha j⟩

/-- Families may vary the two hard scales and the cutoffs. A test
may mix configurations. The soft-line error must be controlled after
the chosen test, which can involve an unbounded normalization. -/
theorem test_iff {ι J : Type} (l : Filter J)
    (test : J → (ι → ℂ) →ₗ[ℂ] ℂ) (p : Model)
    {g : Action.Grad} {pot f v : Wave} (A : EOM p g pot f v)
    (X : ι → MWZ.Late.Legs) (W : ι → Cutoffs) (ks e r h : ι → ℝ) (j : ℕ)
    {d D : ℝ} (hd : 0 < d) (band : ∀ i, HardBand d D (mom (X i).p (X i).q (X i).r (X i).s))
    (equal : ∀ i, equalPairs (X i)) (mass : ∀ i, mag ((X i).p + (X i).q) = ks i)
    (hs : ∀ i, 0 < ks i) (hr : ∀ i, 0 < r i) (hu : ∀ i, r i < 1) (hw : ∀ i, (W i).a ≤ (W i).b)
    (small : Tendsto (fun n => test n (fun i =>
       residual p (mom (X i).p (X i).q (X i).r (X i).s) (ks i) (W i))) l (𝓝 0)) :
    Tendsto (fun n => test n (fun i => contracted4 (W i) p p.BG (X i)) -
      test n (fun i => Ray.clockIntegral p (ks i) (mag (X i).q) (mag (X i).s) j (h i) (e i) (r i)))
      l (𝓝 0) ↔ Tendsto (fun n => test n (fun i =>
        remainder p (X i) (ks i) (e i) (r i) j (h i) (W i))) l (𝓝 0) := by
  have a := fun i => full_identity (e i) j (h i) hd (band i) (equal i) (mass i) (hs i)
    (hr i) (hu i) A (hw i)
  let C := fun i => Ray.clockIntegral p (ks i) (mag (X i).q) (mag (X i).s) j (h i) (e i) (r i)
  let B := fun i => remainder p (X i) (ks i) (e i) (r i) j (h i) (W i)
  let R := fun i => residual p (mom (X i).p (X i).q (X i).r (X i).s) (ks i) (W i)
  have z : (fun i => contracted4 (W i) p p.BG (X i)) = C+B+R := funext a
  rw [z]
  constructor
  · intro t
    have b := t.sub small
    rw [sub_zero] at b
    apply b.congr
    intro n
    change test n (C+B+R) - test n C - test n R = test n B
    rw [map_add,map_add]
    abel
  · intro t
    have b := t.add small
    rw [zero_add] at b
    apply b.congr
    intro n
    change test n B + test n R = test n (C+B+R) - test n C
    rw [map_add,map_add]
    abel
end MWZ.Link
