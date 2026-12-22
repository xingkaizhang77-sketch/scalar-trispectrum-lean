module
public import MWZ.RawLarge
/-! Full soft-channel check with no extra finite addition at the early
vertex. The selected part and the remaining ordering are given at
the integral level. Endpoint orders are explicit. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Spectrum MWZ.Window.Late
open MWZ.Span (phys)
open MWZ.Surface (ray)

include H in
theorem tail_order (w : Cutoffs) {e : ℝ} (he : 0<e) :
    let B := sortedMom (X 0)
    Tendsto (fun h => (timeIntegral w p B e h - (h:ℂ)^3 * Tilt.leading p B w e) /
      (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0) := by
  intro B
  apply (cancellation w p H he).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  dsimp only [B]
  rw [actual_time p H w (mem_Ioi.mp hh)]

def Recovery
    (Y : ℝ → MWZ.Late.Legs) (B K : Mom) {h : ℝ} (hh : 0<h) :=
    ∀ w : Cutoffs, let V := phys w hh
    (∀ s : ℝ, 0<s → leadingOrders collapsed V p s B =
        kept p s B V V + timeIntegral w p K 0 h) ∧
    Tendsto (fun x : ℝ × ℝ => Link.dyson4 V p p.BG (Y x.1) - kept p x.1 B V V -
      timeIntegral w p K x.2 h - Link.complementary V p B) (pos0 ×ˢ pos0) (𝓝 0)

theorem realized (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {k r : ℝ} (hk : 0<k) (hr : 0<r) :
    ∀ᶠ h in pos0, ∃ (hh : 0<h) (Y : ℝ → MWZ.Late.Legs),
      Family Y (Geometry.quad k (r/h)) (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
      Recovery p Y (Geometry.quad k (r/h) 0) (Geometry.quad k r 0) hh := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk)] with h hh
  have e : k ≤ r/h := by rw [le_div_iff₀ hh.1,mul_comm]; exact ((lt_div_iff₀ hk).mp hh.2).le
  obtain ⟨Y,F,m⟩ := physical hk hr hh.1 e
  exact ⟨hh.1,Y,F,fun w => recombine p F g pot hg w _ hh.1 m⟩

include H in
theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α ≠ 0) :
    let K := X 0
    let B := sortedMom K
    let k := mag (K 1)
    let r := mag (K 3)
    (∀ J : Mom, ∀ {h : ℝ} (hh : 0<h), B = Span.change J h → Recovery p Y K J hh) ∧
    (∀ᶠ h in pos0, ∃ (hh : 0<h) (Z : ℝ → MWZ.Late.Legs),
      Family Z (Geometry.quad k (r/h)) (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
      Recovery p Z (Geometry.quad k (r/h) 0) (Geometry.quad k r 0) hh) ∧
    (∀ s : ℝ, 0<s → Mean.Converges (kept p s K)
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s - Trace.harmonics p B)) ∧
    (∀ w : Cutoffs, ∀ e : ℝ, 0<e →
      Tendsto (fun h => (timeIntegral w p B e h - (h:ℂ)^3 * Tilt.leading p B w e) /
        (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0)) ∧
    (∀ s : Past.Arg → ℝ, (∀ᶠ x in Past.Flow, 0<s x) →
      Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2 + released p B z.1.2.2)
        pathAll (𝓝 0)) ∧
    (0<p.c → p.c<1 → ∀ s : Past.Arg → ℝ, (∀ᶠ x in Past.Flow, 0<s x) → ∀ v,
      ¬Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2) pathAll (𝓝 v)) ∧
    (p.c=1 → ∀ s : Past.Arg → ℝ, (∀ᶠ x in Past.Flow, 0<s x) →
      Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2) pathAll (𝓝 0)) ∧
    (p.m<p.l → ∀ s : ℝ, 0<s →
      Tendsto (fun x : ℝ × ℝ × ℝ => (x.1:ℂ) *
        (simultaneous (kept (ray p x.1) s K) x.2.1 x.2.2 -
         TeX.collapsedWave p.α p.Λ p.c (x.1*p.l) (x.1*p.m) (k+k) (r+r) (k*k*r*r)))
        ((atTop : Filter ℝ).curry (pos0.curry pos0)) (𝓝 0)) := by
  have i := H.lower.trans_le (H.refband 1 (by decide)).1
  have j := H.lower.trans_le (H.refband 3 (by decide)).1
  exact ⟨fun J _ hh m w => recombine p H g pot hg w J hh m,
    realized p g pot hg i j,fun _ hs => (four_read p H hl ha hs).elim Mean.unique,
    fun w _ he => tail_order p H w he,full p H hl ha,nonconstant p H hl ha,
    special p H hl ha,fun hr _ hs => large p H ha hr hs⟩
end MWZ.Common
