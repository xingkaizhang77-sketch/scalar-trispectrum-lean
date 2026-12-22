import MWZ

open MWZ MWZ.Window MWZ.Spectrum MWZ.CommonOrder Filter Clock
open MWZ.ExchangeSqueezed (Moving)

namespace IntegrationTest
variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
    (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0 < p.l)
include D pot hg ha hl

theorem sameA (r r' : CommonOrder.Route) (X : ℝ → Mom) (x : General.Path D.k D.t X) :
    CommonOrder.collapsed r p X =ᶠ[pos0] CommonOrder.collapsed r' p X := by
  have H := (CommonOrder.results D p g pot hg ha hl).1
  filter_upwards [((H.routes r).a X x).1, ((H.routes r').a X x).1] with q h k using h.trans k.symm

theorem sameB (r r' : CommonOrder.Route) (X : ℝ → Mom) (s : ℝ → Vec)
    (x : GeneralB.Path D X s) :
    CommonOrder.single r D p (GeneralB.frame X s) =ᶠ[pos0]
    CommonOrder.single r' D p (GeneralB.frame X s) := by
  have H := (CommonOrder.results D p g pot hg ha hl).1
  filter_upwards [((H.routes r).b X s x).1, ((H.routes r').b X s x).1] with q h k
  unfold CommonOrder.single
  rw [h,k]

theorem sameC (r r' : CommonOrder.Route) (R : ℝ) (i j s : ℝ → Vec)
    (hr : 0 < R) (x : Moving R i j s) :
    CommonOrder.squeezed r p i j s =ᶠ[pos0] CommonOrder.squeezed r' p i j s := by
  have H := (CommonOrder.results D p g pot hg ha hl).1
  filter_upwards [((H.routes r).c R i j s hr x).1, ((H.routes r').c R i j s hr x).1] with q h k
  unfold CommonOrder.squeezed
  rw [h,k]

#print axioms sameA
#print axioms sameB
#print axioms sameC
theorem syncedA (r : CommonOrder.Route) (X : ℝ → Mom) (x : General.Path D.k D.t X) :
    (fun q => SyncedPast.read (SyncedPast.collapsed p (X q) q)) =ᶠ[pos0]
      CommonOrder.collapsed r p X :=
  ((ScalarExchange.clock_signals D p g pot hg ha hl).1.routes r).2.a X x

theorem syncedB (r : CommonOrder.Route) (X : ℝ → Mom) (s : ℝ → Vec)
    (x : GeneralB.Path D X s) :
    SyncedPast.signalB D p (GeneralB.frame X s) =ᶠ[pos0] CommonOrder.single r D p (GeneralB.frame X s) := by
  filter_upwards [((ScalarExchange.clock_signals D p g pot hg ha hl).1.routes r).2.b X s x] with q h
  unfold SyncedPast.signalB CommonOrder.single
  rw [h]

theorem syncedC (r : CommonOrder.Route) (R : ℝ) (i j s : ℝ → Vec)
    (hr : 0 < R) (x : Moving R i j s) :
    SyncedPast.signalC p i j s =ᶠ[pos0] CommonOrder.squeezed r p i j s := by
  filter_upwards [((ScalarExchange.clock_signals D p g pot hg ha hl).1.routes r).2.c R i j s hr x] with q h
  unfold SyncedPast.signalC CommonOrder.squeezed
  rw [h]

#print axioms syncedA
#print axioms syncedB
#print axioms syncedC

end IntegrationTest

/- Check the finite family and the leading result on the same model. -/
open Complex Filter Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
open MWZ MWZ.Window MWZ.Spectrum
theorem IntegrationTest.sameScale (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
    (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l)
    (n : ℝ) (hn : 0<n) (K : Mom) (k : Central.route D K) (j : ℕ)
    (o : CommonOrder.Route) (X : ℝ → Mom) (x : General.Path D.k D.t X)
    (Y : ℝ → Mom) (s : ℝ → Vec) (y : GeneralB.Path D Y s)
    (i l t : ℝ → Vec) (z : ExchangeSqueezed.Moving D.k i l t) :
    let p' := Central.scale p n
    Tendsto (fun q => CommonOrder.collapsed o p' X q - Central.A (General.setS D q) p' j) pos0 (𝓝 0) ∧
    Tendsto (fun q => CommonOrder.single o D p' (GeneralB.frame Y s) q -
      q^(3/2:ℝ) * (Central.B (General.setR D (ExchangeSingle.total D*q)) p' K).re) pos0 (𝓝 0) ∧
    Tendsto (fun q => CommonOrder.squeezed o p' i l t q -
      ↑(q^(3/2:ℝ))*Central.C D p' q) pos0 (𝓝 0) ∧
    (p.m < p.l → Central.Leading D p K j) := by
  have r := CommonOrder.results D p g pot hg ha hl
  have u := (r.2.1 n hn).routes o
  exact ⟨(u.a X x).2.2 j, (u.b Y s y).2.2.2 K k, u.centralC i l t z, fun h => r.2.2 h K k j⟩
#print axioms IntegrationTest.sameScale
