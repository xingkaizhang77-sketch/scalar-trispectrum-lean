module
public import MWZ.SectorUniform
public import MWZ.SwitchSum
public import MWZ.CentralResult
/-! The two leading projections recombine to the very same 98-term
channel. With switching off, recover the rectangular and ordered bulk
integrals and the full boundary contribution, including a tie. -/
open Complex Filter Set Clock Clock.Bulk Clock.BD.Schlafli
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Probe MWZ.Sector
variable (w : Cutoffs) (p : Model) {k r s : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s)
include hk hr hs

theorem leading_channel (e : ℝ) :
    leading w p k r e 0 s true + leading w p k r e 0 s false =
      Sample.channel p (Geometry.quad k r 0) (approxMode s p.m) e 0 collapsed w := by
  obtain ⟨_,H⟩ := Geometry.realizable hk hr
  rw [Sample.channel_eq w p e 0 hs H.lower H.refband (by rw [H.zero.1,H.zero.2,zero_add]),
    Sample.initial,add_comm]
  rfl

theorem leading_sum (hw : w.a≤w.b) :
    leading w p k r 0 0 s true + leading w p k r 0 0 s false =
      Local.four p s (Geometry.quad k r 0) w w +
        Central.orderedBulk w p (Central.low (Geometry.quad k r 0))
          (Central.high (Geometry.quad k r 0)) 0 +
        Central.boundary w p (Order.sortedMom (Geometry.quad k r 0)) := by
  obtain ⟨_,H⟩ := Geometry.realizable hk hr
  let K := Geometry.quad k r 0
  have m : K 0+K 1+(K 2+K 3)=0 := by rw [H.zero.1,H.zero.2,zero_add]
  have f := Order.all w p H.lower H.refband m H.pairs
  rw [Central.classified w p _ hw (Trace.pos H 1) (Trace.pos H 3)
      (Trace.aligned H).1.1 (Trace.aligned H).1.2,
    Central.normalized w p _ hw (Trace.pos H 1) (Trace.pos H 3)
      (Trace.aligned H).1.1 (Trace.aligned H).1.2 (Central.first_zero H) (Trace.aligned H).2,
    Central.contact_exact] at f
  rw [leading_channel w p hk hr hs,Sample.same,Switch.channel w p 0 hs H.lower H.refband m,
    Switch.release w p hs H.lower H.refband m,Local.split_channel w p hs H.lower H.refband m,
    add_assoc,show Central.orderedBulk w p (Central.low K) (Central.high K) 0 +
      Central.boundary w p (Order.sortedMom K) = Local.ordering p w K by
        rw [f,Central.boundary,Central.low,Central.high,add_assoc]]
  rw [Local.four,Local.ordering,Local.constantPart,Local.edge_eq]
  abel

end MWZ.ExchangeDiff
