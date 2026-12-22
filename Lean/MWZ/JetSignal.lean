module
public import MWZ.JetFold
/-! Absolute waveforms with no branch-averaged boundary in the input.
The local term is evaluated in order of increasing hard scale. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Branch (Point joint)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def signal (s : ℝ) (K : Mom) (t : Point) :=
  off p (sortedMom K) t + Branch.diagonal p s K t

include H in
lemma early : sortedMom (X 0) 0 + sortedMom (X 0) 1 = 0 := by
  simp only [sortedMom]
  split
  · exact H.zero.2
  · exact H.zero.1

include H in
theorem local_limit (hl : 0 < p.l) (ha : p.α ≠ 0) :
    let K := X 0
    let B := sortedMom K
    Tendsto (off p B) joint
      (𝓝 (Local.printedLocal p (mag (K 1)) (mag (K 3)) - Trace.harmonics p B)) := by
  intro K B
  rw [← sorted p H ha]
  exact integral p B (Trace.pos H 1) (Trace.pos H 3) (Trace.aligned H).1.1
    (Trace.aligned H).1.2 (early H) (Trace.aligned H).2 hl

include H in
theorem waveform (hl : 0 < p.l) (ha : p.α ≠ 0)
    (s : Point → ℝ) (hs : ∀ᶠ t in joint, 0<s t) :
    let K := X 0
    let k := mag (K 1)
    let r := mag (K 3)
    Tendsto (fun t => signal p (s t) K t -
      TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r (s t)) joint
        (𝓝 (-Trace.harmonics p (sortedMom K))) := by
  intro K k r
  have g := ((local_limit p H hl ha).sub_const (Local.printedLocal p k r)).add
    (Branch.diagonal_limit p H ha s hs)
  dsimp only [k,r,K] at g
  rw [add_zero,sub_right_comm,sub_self,zero_sub] at g
  apply g.congr
  intro t
  change _ = signal p (s t) K t - Moving.paper p (K 1) (K 3) (s t)
  rw [Local.sum_paper,signal]
  simp only [K,Probe.printed]
  abel

include H in
theorem test (hl : 0 < p.l) (ha : p.α ≠ 0)
    (s : Point → ℝ) (hs : ∀ᶠ t in joint, 0<s t) :
    let K := X 0
    Tendsto (fun t => signal p (s t) K t - Moving.paper p (K 1) (K 3) (s t))
      joint (𝓝 0) ↔ Trace.harmonics p (sortedMom K) = 0 := by
  intro K
  have h := waveform p H hl ha s hs
  constructor
  · intro x
    exact neg_eq_zero.mp (tendsto_nhds_unique h x)
  · intro e
    dsimp only [K] at e
    dsimp only at h
    rw [e,neg_zero] at h
    exact h
end MWZ.Surface
