module
public import MWZ.ExchangeOrderRead
/-! Subtraction and restoration in one collapsed-channel readout.
The finite-interval identity specifies exactly the integral restored by
the rectangular and ordered finite parts. No equality of two unrelated
regularization schemes is postulated. -/
open Complex Filter Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Probe
variable (p : Model) (k r : ℝ)

/-- Keep the ordinary limit of the remainder, and apply the central
finite part, including the ordered subtraction, to the reference term. -/
def reading (n : ℕ) (s : ℝ) :=
  endValue p k r s + Central.treeWave p (Geometry.quad k r 0) n s

structure Restored : Prop where
  realLimits : Successive p k r
  reconstruction : ∀ s : ℝ, 0<s → ∀ x y : ℝ,
    let w := clip (surface x) y
    let K := Geometry.quad k r 0
    Sample.read w p 0 0 (Geometry.quad k r) s - Central.boundary w p (Order.sortedMom K) =
      subtracted p k r s x 0 y + (Local.four p s K w w +
        Central.orderedBulk w p (Central.low K) (Central.high K) 0)
  finitePart : ∀ n : ℕ, ∀ s : ℝ, 0<s →
    let K := Geometry.quad k r 0
    (∀ z : ℂ, Central.Reads p K n s z ↔ reading p k r n s = endValue p k r s + z) ∧
    Central.Components p K n s ∧ ∀ j, reading p k r j s = reading p k r n s
  soft : ∀ n : ℕ, Tendsto (fun s => reading p k r n s -
    (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s : ℂ)) pos0 (𝓝 0)

variable {k r} (hk : 0<k) (hr : 0<r)
include hk hr

theorem restored (ha : p.α ≠ 0) (hl : 0<p.l) : Restored p k r := by
  obtain ⟨_,H⟩ := Geometry.realizable hk hr
  let K := Geometry.quad k r 0
  have h (n : ℕ) (s : ℝ) (hs : 0<s) := Central.measured p n s H ha hs
  have v (n : ℕ) (s : ℝ) (hs : 0<s) := Central.from_windows p K n s (h n s hs)
  refine ⟨successive p hk hr,?_,?_,?_⟩
  · intro s hs x y w M
    have q := (leading_channel w p hk hr hs 0).symm.trans
      (leading_sum w p hk hr hs (min_le_right _ _))
    dsimp only [subtracted,w,M] at *
    rw [q]
    abel
  · intro n s hs M
    have a := (Central.evaluation p n K s (Central.sorted H).1 (h n s hs)).1
    refine ⟨?_,Central.components p M n s (Central.sorted H).1 ha hl
        (a.symm ▸ h n s hs),?_⟩
    · intro z
      rw [reading,v n s hs,add_right_inj]
      exact ⟨fun u => Central.unique p M n s (h n s hs) u,fun eq => eq ▸ h n s hs⟩
    · intro j
      rw [reading,reading,v j s hs,v n s hs]
  · intro n
    obtain ⟨_,b,_,d⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
    apply (successive p hk hr).2.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have q := (Central.finite p n s H ha hs _).mp (h n s hs)
    have i : Central.windowValue p K s =
        (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s : ℂ) := by
      simpa only [K,Geometry.quad,Link.mom,b,d] using q
    rw [reading,v n s hs,← i,add_sub_cancel_right]
end MWZ.ExchangeDiff
