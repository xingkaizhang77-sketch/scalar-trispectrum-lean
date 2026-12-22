module
public import MWZ.EndLocal
/-! Factorized parts, including both phases of each type. The regulator
scales may tend to infinity independently. The ordered remainder is
displayed separately, without an exchange of the hierarchy limits. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def signal (s : ℝ) (K : Mom) (A : ℝ) (t : Point) := off p K A t + diagonal p s K t

include H in
theorem waveform (ha : p.α≠0) :
    let K := X 0
    let k := mag (K 1)
    let r := mag (K 3)
    ∀ᶠ A in atTop, ∀ s : Point → ℝ, (∀ᶠ t in joint, 0<s t) →
      Tendsto (fun t => signal p (s t) K A t -
        TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r (s t)) joint (𝓝 0) := by
  intro K k r
  filter_upwards [off_limit p H ha] with A j
  intro s hs
  have y := (j.sub_const (Local.printedLocal p k r)).add (diagonal_limit p H ha s hs)
  dsimp only [k,r,K] at y
  rw [sub_self,zero_add] at y
  apply y.congr
  intro t
  change _ = signal p (s t) K A t - Moving.paper p (K 1) (K 3) (s t)
  rw [Local.sum_paper,signal]
  simp only [K,Probe.printed]
  abel

include H in
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0<p.l) (ha : p.α≠0) :
    let K := X 0
    let B := sortedMom K
    let k := mag (K 1)
    let r := mag (K 3)
    (∀ w, Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - Local.four p s K w w)
      pos0 (𝓝 (Order.orderedRest w p B + Link.complementary w p K))) ∧
    (∀ q b u, ∀ t : ℝ, 0<t →
      let E := surface p (K 0) (K 1) q b (index p.m u)
      Tendsto (observation E t⁻¹) pos0 (𝓝 (close E t))) ∧
    (∀ q b u, ∀ t : ℝ, 0<t →
      let E := surface p (K 2) (K 3) q b (index p.m u)
      Tendsto (observation E t⁻¹) pos0 (𝓝 (close E t))) ∧
    (∀ᶠ A in atTop, Tendsto (off p K A) joint (𝓝 (Local.printedLocal p k r))) ∧
    (∀ s : Point → ℝ, (∀ᶠ t in joint, 0<s t) →
      Tendsto (fun t => diagonal p (s t) K t - Probe.printed p (s t) K) joint (𝓝 0)) ∧
    (∀ᶠ A in atTop, ∀ s : Point → ℝ, (∀ᶠ t in joint, 0<s t) →
      Tendsto (fun t => signal p (s t) K A t -
        TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r (s t)) joint (𝓝 0)) ∧
    Tendsto (fun t => Past.test p B t + released p B t.2.2) Past.Flow (𝓝 0) ∧
    (p.c=1 → Tendsto (Past.test p B) Past.Flow (𝓝 0)) ∧
    (0<p.c → p.c<1 → ∀ z : ℂ, ¬Tendsto (Past.test p B) Past.Flow (𝓝 z)) := by
  have h := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  obtain ⟨_,_,_,_,_,_,t,j,u⟩ := Past.paper p H g pot hg hlam ha
  exact ⟨fun w => Order.combined p H g pot hg w,
    boundary p h H.pairs.1 H.zero.1,boundary p l H.pairs.2 H.zero.2,
    off_limit p H ha,diagonal_limit p H ha,waveform p H ha,t,j,u⟩
end MWZ.Branch
