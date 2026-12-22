module
public import MWZ.TraceIntegral
/-! Unfiltered soft limit, with the finite homogeneous part removed
from the ordered remainder and integrated separately. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Order MWZ.Link MWZ.Probe
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)

include H in
lemma band : MWZ.Window.Late.HardBand d D (sortedMom (X 0)) := by
  rw [sortedMom]
  split
  · exact mirror_band H.refband
  · exact H.refband

include H in
lemma aligned : let K := sortedMom (X 0)
    (mag (K 0) = mag (K 1) ∧ mag (K 2) = mag (K 3)) ∧ K 2 + K 3 = 0 := by
  simp only [sortedMom]
  split
  · exact ⟨⟨H.pairs.2,H.pairs.1⟩,H.zero.1⟩
  · exact ⟨H.pairs,H.zero.2⟩

include H in
lemma pos (n : ℕ) (hn : n < 4 := by decide) : 0 < mag (sortedMom (X 0) n) :=
  H.lower.trans_le (band H n hn).1

def term (w : Cutoffs) := signal p (sortedMom (X 0)) (pos H 1) w.a w
def rest (w : Cutoffs) := other p (sortedMom (X 0)) (pos H 0) (pos H 1) w

theorem partition (w : Cutoffs) :
    orderedRest w p (sortedMom (X 0)) = rest p H w - term p H w :=
  ordered p _ _ _ (pos H 2) (pos H 3) w (aligned H).1.1

theorem physical (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs) :
    Tendsto (fun s => dyson4 w p p.BG (Y s) -
      (Local.four p s (X 0) w w - term p H w)) (𝓝[>] 0)
      (𝓝 (rest p H w + complementary w p (X 0))) := by
  have h := (Order.combined p H g pot hg w).add_const (term p H w)
  rw [partition p H w,show rest p H w - term p H w + complementary w p (X 0) +
    term p H w = rest p H w + complementary w p (X 0) by abel] at h
  exact h.congr (fun _ => by abel)

theorem comparison (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0 < p.l)
    (ha : p.α ≠ 0) :
    let K := sortedMom (X 0)
    (∀ w, Tendsto (fun s => dyson4 w p p.BG (Y s) - (Local.four p s (X 0) w w - term p H w))
      (𝓝[>] 0) (𝓝 (rest p H w + complementary w p (X 0)))) ∧
    (∀ s : ℝ, 0 < s → ∀ z, Twice (Local.four p s (X 0)) z ↔
      z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
         (mag (X 0 3)) (mag (X 0 3)) s:ℂ)) ∧
    (∀ a : ℝ, Reads (signal p K (pos H 1) a) (Flux.afterLate p K (pos H 1) a)) ∧
    Tendsto (Flux.afterLate p K (pos H 1)) atBot (𝓝 (harmonics p K)) ∧
    (∀ q b : Bool, ∀ a : ℝ, ∀ h : a < 0, Tendsto
      (fun z => smallPart p (pos H 0) (pos H 1) q b h z / envelope z.1) two (𝓝 0)) := by
  obtain ⟨r,t⟩ := evaluation p _ (pos H 1) (pos H 3) (aligned H).1.2 (aligned H).2 hlam
  exact ⟨physical p H g pot hg,fun s hs z =>
    ((Order.compare p H g pot hg ha).2 s hs z).1,r,t,
    fun q b _ h => smaller p (pos H 0) (pos H 1) q b (aligned H).1.1 h⟩
end MWZ.Trace
