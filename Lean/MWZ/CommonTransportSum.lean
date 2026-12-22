module
public import MWZ.CommonTransportPlacement
public import MWZ.CommonSurface
/-! Same signed and cyclic combinations as Orders.B/C.totalAt.
No single unsummed direct branch is assigned a finite part. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC MWZ.Orders
variable {a : Bool} {r b t : ℝ} {W : Wave} {F G : Kernel}
set_option maxHeartbeats 1500000

open MWZ.Window MWZ.External MWZ.CommonOuter
open MWZ.Attach (cycle)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSingle (total)
open Clock.Bulk.SK MWZ.BoundaryAgreement
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave} {K : Mom}
    {R q : ℝ} {i j s : ℝ → Vec} {D : Central.Data} {X : ℝ → Mom}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)

structure Placed (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  charged : ∀ o, Loss (Orders.B.row p K q o) (currentRow p K q o) 0
  box : Loss (Orders.B.cRow p K q) (pairRow p K q) 0
  other : ∀ r t v, Loss (Orders.B.eRow p B K r t v q) (neutralRow p K r t v q) 0

include h hp ha
lemma place (l : OpenLegs K q) (hq : 0<q) :
    Placed p (f 0) K q := by
  have w := CommonBC.placed h hp ha l hq
  have j (o : Option Bool) : Loss (Orders.B.row p K q o) (currentRow p K q o) 0 := by
    have c (a) := of_vanish (w.currents o a).stable (CommonBC.vanish hp ha l hq o a)
    have z := ((c true).add (c false)).scale (Attach.norm p)
    rw [add_zero,mul_zero] at z
    exact z
  refine ⟨j,?_,?_⟩
  · have z := (j (some true)).add (j (some false))
    rw [add_zero] at z
    exact z
  · intro r t v
    have n (a) := (of_vanish (w.neutral a) (CommonBC.vanishE h hp ha l hq a)).scale (Attach.norm p)
    have z := ((n true).add (n false)).scale (Triangle.norm r t v)
    rw [mul_zero,add_zero,mul_zero] at z
    exact z

lemma combine4 (hq : 0<q) (li : OpenLegs K q) (lj : OpenLegs (cycle K) q)
    (lk : OpenLegs (cycle (cycle K)) q) (r t v : ℝ) :
    Loss (Orders.B.totalAt p (f 0) K r t v q) (atB p K r t v q)
      (Triangle.norm r t v * adjust p q (ExchangeDirect.constantAt (cycle (cycle K)))) := by
  have w := place h hp ha li hq
  have x := place h hp ha lj hq
  have d := place h hp ha lk hq
  let M := Triangle.norm r t v
  have y := (((w.charged none).add (x.charged none)).add (d.charged none)).scale M
  have z := ((w.other r t v).add (x.other t v r)).add (d.other v r t)
  have j := ((x.box.add d.box).add w.box).scale M
  have m := ((((CommonTransport.directB h hp ha lk hq).scale M).add y).add z).add j
  simp only [add_zero,mul_zero] at m
  exact m

lemma combine3 (c : ExchangeSqueezed.Moving R i j s) (hq : 0<q)
    (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Loss (Orders.C.totalAt p (f 0) i j s q) (atC p i j s q) (offsetC p i j q) := by
  have l := CommonBC.bis h hp ha c hq hi hj
  have r := CommonBC.bis h hp ha c.swap hq hj hi
  have t (a) := of_vanish (l.mixed a) (CommonBC.vanishU h hp ha c hq hi hj a)
  have v (a) := of_vanish (r.mixed a) (CommonBC.vanishU h hp ha c.swap hq hj hi a)
  have u (a) := CommonBC.vanishG h hp ha c hq hi hj a
  have w := of_vanish l.slope (((u false).add (u true)).congr
    (by intro e he b hb x hx;ring))
  have m := ((CommonTransport.directC_eq h hp ha c hq hi hj).add w).add
    (((t false).add (t true)).add ((v false).add (v true)))
  simp only [add_zero] at m
  exact m

end MWZ.CommonTransport
