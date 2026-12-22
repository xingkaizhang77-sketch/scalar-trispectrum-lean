module
public import MWZ.SyncedPastMain
public import MWZ.SyncedPastCurve
public import MWZ.CommonOrderReadings
/-! Comparison with the readings 01–04 and BD. The common
lower endpoint belongs to the tilted integrals. This theorem does not
introduce any alternative joint average of real initial times. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

open MWZ.GeneralB (frame)
open MWZ.ExchangeSqueezed (Moving)
open MWZ.ExchangeSingle (total)
variable {D : Central.Data} {p : Model} {g : Action.Grad} {pot : Wave}

structure Matches (r : CommonOrder.Route) (D : Central.Data) (p : Model) : Prop where
  a : ∀ X, General.Path D.k D.t X →
    (fun q => read (collapsed p (X q) q)) =ᶠ[pos0] CommonOrder.collapsed r p X
  b : ∀ X s, GeneralB.Path D X s →
    (fun q => read (fourth D p (frame X s q) q)) =ᶠ[pos0] CommonOrder.rawB r D p (frame X s)
  c : ∀ R i j s, 0<R → Moving R i j s →
    (fun q => read (squeezed p i j s q)) =ᶠ[pos0] CommonOrder.rawC r p i j s

theorem matches_read (r : CommonOrder.Route) (v : Predictions D p g pot) : Matches r D p := by
  constructor
  · intro X h
    filter_upwards [(v.a X h).1,(v.old.a X h).1] with q l m using l.equal.trans (CommonOrder.same r m).symm
  · intro X s h
    filter_upwards [(v.b X s h).1,(v.old.b X s h).1] with q l m using l.equal.trans (CommonOrder.same r m).symm
  · intro R i j s h u
    filter_upwards [(v.c R i j s h u).1,(v.old.c R i j s h u).1] with q l m using l.equal.trans (CommonOrder.same r m).symm

structure Combined (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave) : Prop where
  finiteWindows : Windows
  synced : Predictions D p g pot
  routes : ∀ r, CommonOrder.Signals r D p ∧ Matches r D p
  a : ∀ X, General.Path D.k D.t X → ∀ j,
    Tendsto (fun q => read (collapsed p (X q) q) - Central.A (General.setS D q) p j) pos0 (𝓝 0)
  b : ∀ X s, GeneralB.Path D X s → ∀ K, Central.route D K →
    Tendsto (fun q => signalB D p (frame X s) q - q^(3/2:ℝ) *
      (Central.B (General.setR D (total D*q)) p K).re) pos0 (𝓝 0)
  c : ∀ i j s, Moving D.k i j s →
    Tendsto (fun q => signalC p i j s q - ↑(q^(3/2:ℝ)) * Central.C D p q) pos0 (𝓝 0)

theorem combine (v : Predictions D p g pot) : Combined D p g pot := by
  have t := CommonOrder.signals .bd v.old
  have u := matches_read .bd v
  refine ⟨windows,v,fun r => ⟨CommonOrder.signals r v.old, matches_read r v⟩,?_,?_,?_⟩
  · intro X x j
    apply ((t.a X x).2.2 j).congr'
    filter_upwards [u.a X x] with q l
    rw [l]
  · intro X s x K k
    apply ((t.b X s x).2.2.2 K k).congr'
    filter_upwards [u.b X s x] with q l
    unfold signalB CommonOrder.single
    rw [l]
  · intro i j s x
    apply (t.centralC i j s x).congr'
    filter_upwards [u.c D.k i j s D.hk x] with q l
    unfold signalC CommonOrder.squeezed
    rw [l]

end MWZ.SyncedPast

namespace MWZ.ScalarExchange
open MWZ.Window MWZ.SyncedPast

/-- The leading clock signals from scalar exchange in the three soft limits of Section 6,
at finite parameters and under the common large-parameter scaling. -/
theorem clock_signals (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
    (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Combined D p g pot ∧
    (∀ n : ℝ, 0<n → Combined D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  obtain ⟨v,w,x⟩ := results D p g pot hg ha hl
  exact ⟨combine v,fun n h => combine (w n h),x⟩

end MWZ.ScalarExchange
