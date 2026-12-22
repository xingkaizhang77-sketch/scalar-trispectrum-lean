module
public import MWZ.JetLarge
/-! Compare the independently regulated integral with the finite
window split, the exact finite formulas and the leading ray. The
remaining terms in the Dyson sum are explicit. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Branch (Point joint)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Spectrum
include H in
theorem agreement (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    Tendsto (fun x : (ℝ × ℝ) × Point =>
      Shared.simultaneous (Mean.split p H s) x.1.1 x.1.2 - signal p s (X 0) x.2)
      ((pos0.curry pos0) ×ˢ Branch.joint) (𝓝 0) := by
  let K := X 0
  let F := Moving.paper p (K 1) (K 3) s
  let Z := Trace.harmonics p (sortedMom K)
  have t := ((Mean.result p H g pot hg hl ha hs).2.2.2 (F-Z)).2.2.mpr rfl
  have i := (iterated t).comp (show Tendsto Prod.fst ((pos0.curry pos0) ×ˢ Branch.joint)
    (pos0.curry pos0) from tendsto_fst)
  have j := (waveform p H hl ha (fun _ => s) (.of_forall fun _ => hs)).comp
    (show Tendsto Prod.snd ((pos0.curry pos0) ×ˢ Branch.joint) joint from tendsto_snd)
  have v := (i.sub_const F).sub j
  change Tendsto _ _ (𝓝 (F-Z-F - -Z)) at v
  rw [show F-Z-F - -Z = 0 by abel] at v
  apply v.congr
  intro x
  change _ - F - (_ - F) = _
  rw [sub_sub_sub_cancel_right]
  rfl

include H in
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hl : 0<p.l) (ha : p.α ≠ 0) :
    let K := X 0
    let B := sortedMom K
    let k := mag (K 1)
    let r := mag (K 3)
    (∀ w, Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - Mean.split p H s w w)
      pos0 (𝓝 (Trace.rest p H w + Link.complementary w p K))) ∧
    (∀ s : ℝ, 0<s → Tendsto (fun x : (ℝ × ℝ) × Point =>
      Shared.simultaneous (Mean.split p H s) x.1.1 x.1.2 - signal p s K x.2)
      ((pos0.curry pos0) ×ˢ Branch.joint) (𝓝 0)) ∧
    (∀ s : Point → ℝ, (∀ᶠ t in joint, 0<s t) →
      Tendsto (fun t => signal p (s t) K t -
        TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r (s t)) joint
          (𝓝 (-Trace.harmonics p B))) ∧
    (∀ s : Point → ℝ, (∀ᶠ t in joint, 0<s t) →
      (Tendsto (fun t => signal p (s t) K t - Moving.paper p (K 1) (K 3) (s t)) joint (𝓝 0)
        ↔ Trace.harmonics p B = 0)) ∧
    (p.c=1 → Trace.harmonics p B = 0) ∧
    (0<p.c → p.c<1 → ∀ u, Trace.mode p B u ≠ 0) ∧
    (p.c≠0 → p.c≠1 → ∀ q b u,
       ¬Tendsto (fun t => bare p (K 0) (K 1) q t b (index p.m u)) atTop
         (𝓝 (out p (K 1) q b (index p.m u)))) ∧
    Tendsto (fun x : Past.Arg × Point =>
      Past.test p B x.1 - rate p B x.1.2.2 x.2) (Past.Flow.curry joint) (𝓝 0) ∧
    (0<p.c → p.c<1 → ∀ z : ℂ, ¬Tendsto (Past.test p B) Past.Flow (𝓝 z)) ∧
    (p.m<p.l → ∀ s : ℝ, 0<s →
      Tendsto (fun x : ℝ × Point => (x.1:ℂ) *
        (signal (ray p x.1) s K x.2 -
         TeX.collapsedWave p.α p.Λ p.c (x.1*p.l) (x.1*p.m) (k+k) (r+r) (k*k*r*r)))
        ((atTop : Filter ℝ).curry joint) (𝓝 0)) := by
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  exact ⟨Mean.finite p H g pot hg,fun _ hs => agreement p H g pot hg hl ha hs,
    waveform p H hl ha,test p H hl ha,Trace.zero p _ (Trace.pos H 1) (Trace.pos H 3),
    Trace.nonzero p _ (Trace.pos H 1) (Trace.pos H 3) hl ha,
    fun hc hn q u => check_edge p b q u H.pairs.1 H.zero.1 hl ha hc hn,
    agree p H hl ha,Past.obstruction p H hl ha,fun hr _ hs => large p H ha hr hs⟩
end MWZ.Surface
