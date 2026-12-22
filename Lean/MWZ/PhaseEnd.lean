module
public import MWZ.PhaseRectangle
/-! The late-power line on a rectangle gives the same two nonlocal
components whichever endpoint is integrated first. No interchange
with a single global Abel mean is asserted. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {X : ℝ → Mom} {Y : ℝ → MWZ.Late.Legs} {a d D s : ℝ}
    (H : Family Y X a d D)
include H
theorem read_reverse (hs : 0<s) (ha : p.α ≠ 0) :
    Twice (fun r l => diagonal p s (X 0) l r) (printed p s (X 0)) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have z : mag (X 0 0 + X 0 1) = 0 := by rw [H.zero.1];simp [mag,scalar]
  have t : mag (X 0 2 + X 0 3) = 0 := by rw [H.zero.2];simp [mag,scalar]
  have pair (u q : Bool) : Twice (fun r l => paired p s (X 0) u q l r)
      (joinedAt s p.m u (out p (X 0 1) q) (out p (X 0 3) (!q))) := by
    have e := product_read (direct_read p l H.pairs.2 t (!q) u)
      (direct_read p j H.pairs.1 z q u) (amplitude s p.m u)
    simp only [sumAt,score,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at e
    convert e using 1
    · funext r w
      exact congrArg (amplitude s p.m u * ·) (mul_comm _ _)
    · exact congrArg (amplitude s p.m u * ·) (mul_comm _ _)
  rw [printed,← both p (X 0 1) (X 0 3) j l ha hs]
  simp only [diagonal,signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))

theorem ordered_signal (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hs : 0 < s) (ha : p.α ≠ 0) :
    (∀ w, Tendsto (source p Y w s) atTop (𝓝 (twoEnds p s (X 0) w w))) ∧
    (∀ z, Twice (twoEnds p s (X 0)) z ↔ z = printed p s (X 0)) ∧
    (∀ z, Twice (fun r l => twoEnds p s (X 0) l r) z ↔ z = printed p s (X 0)) := by
  have h (i : ℕ) (hi : i<4) := H.lower.trans_le (H.refband i hi).1
  have swap : twoEnds p s (X 0) = diagonal p s (X 0) :=
    funext fun _ => funext fun _ => physical_pair p hs _ h _ _
  rw [swap]
  obtain ⟨lim,read⟩ := signal p H g pot hg hs ha
  have other := read_reverse p H hs ha
  exact ⟨lim,read,fun _ => ⟨fun r => r.unique other,fun e => e.symm ▸ other⟩⟩
end MWZ.Probe
