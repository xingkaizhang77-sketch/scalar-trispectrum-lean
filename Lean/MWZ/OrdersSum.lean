module
public import MWZ.OrdersB
public import MWZ.OrdersC
public import MWZ.OrdersOrdered
/-! Agreement with the original ε-dependent readout, preserving cyclic
placements, both contractions of (c) and the two hard placements of (C). -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.GeneralB

structure Matched (F : Field) (Z : Wave) : Prop where
  tends : VacuumValue Z
  orders : Proven F (limUnder pos0 Z)

variable {F G : Field} {Z Y : Wave}
theorem Matched.add (a : Matched F Z) (b : Matched G Y) :
    Matched (fun e w => F e w + G e w) (fun e => Z e + Y e) := by
  have c := Tendsto.add a.tends b.tends
  constructor
  · rw [VacuumValue,c.limUnder_eq]; exact c
  rw [c.limUnder_eq]
  exact a.orders.add b.orders
theorem Matched.scale (a : Matched F Z) (c : ℂ) :
    Matched (fun e w => c * F e w) (fun e => c * Z e) := by
  have d := Tendsto.const_mul c a.tends
  constructor
  · rw [VacuumValue,d.limUnder_eq]; exact d
  rw [d.limUnder_eq]
  exact a.orders.scale c
theorem matched {z : ℂ} (a : Proven F z) :
    Matched F (fun e => limUnder Tilt.ends (F e)) := by
  obtain ⟨u,t,h⟩ := a.joint
  have r : Tendsto (fun e => limUnder Tilt.ends (F e)) pos0 (𝓝 z) :=
    t.congr' (h.mono fun _ d => d.limUnder_eq.symm)
  constructor
  · rw [VacuumValue,r.limUnder_eq]; exact r
  rw [r.limUnder_eq]; exact a

namespace B
open MWZ.Attach (cycle)
open MWZ.ExchangeSurface MWZ.ExchangeCharged MWZ.ExchangeCarrier
open MWZ.Window MWZ.ExchangeSingle
open Clock.Bulk.SK
variable {p : Model} {K : Mom} {B : ℂ} {q : ℝ}
def row (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) : Field :=
  fun e w => Attach.norm p * (outer p K q o true e w + outer p K q o false e w)
def cRow (p : Model) (K : Mom) (q : ℝ) : Field :=
  fun e w => row p K q (some true) e w + row p K q (some false) e w
def eRow (p : Model) (B : ℂ) (K : Mom) (r t u q : ℝ) : Field :=
  fun e w => Triangle.norm r t u * (Attach.norm p * neutral p B K q true e w +
    Attach.norm p * neutral p B K q false e w)
def totalAt (p : Model) (B : ℂ) (K : Mom) (r t u q : ℝ) : Field :=
  fun e w =>
    Triangle.norm r t u * ExchangeDirect.partialD p B (fun _ => cycle (cycle K)) e q w +
    Triangle.norm r t u * (row p K q none e w + row p (cycle K) q none e w +
      row p (cycle (cycle K)) q none e w) +
    (eRow p B K r t u q e w + eRow p B (cycle K) t u r q e w +
      eRow p B (cycle (cycle K)) u r t q e w) +
    Triangle.norm r t u * (cRow p (cycle K) q e w + cRow p (cycle (cycle K)) q e w +
      cRow p K q e w)

lemma currents (k : HardAt p B K q) (v : All p B K q) (o : Option Bool) :
    Matched (row p K q o) (fun e => Attach.norm p *
      ExchangeCharged.integral p (fun _ => K) o q e) := by
  have a (b : Bool) : Matched (outer p K q o b)
      (unexpanded p b (ExchangeCharged.physical p (fun _ => K) o b) q) :=
    ⟨(k.charged o b).value,(v.currents o b).2⟩
  simp only [ExchangeCharged.integral,Fintype.sum_bool]
  exact ((a true).add (a false)).scale _

lemma rowE (k : HardAt p B K q) (v : All p B K q) (r t u : ℝ) :
    Matched (eRow p B K r t u q) (exterior p B (fun _ => K) r t u q) := by
  have a (b : Bool) : Matched (neutral p B K q b) (readE p B (fun _ => K) b q) :=
    ⟨(k.neutral b).value,v.other b⟩
  exact (((a true).scale (Attach.norm p)).add ((a false).scale (Attach.norm p))).scale
    (Triangle.norm r t u)

lemma rowC (k : HardAt p B K q) (v : All p B K q) :
    Matched (cRow p K q) (currentC p (fun _ => K) q) :=
  (currents k v (some true)).add (currents k v (some false))

theorem complete (X : ℝ → Mom) (r t u : ℝ)
    (k : EndsAt p (X q) q) (v : Inspection p p.BG (X q) q) :
    Matched (totalAt p p.BG (X q) r t u q) (ExchangeSingle.integrated p p.BG X r t u q) := by
  have d := matched v.direct
  have b := ((currents k.first v.first none).add (currents k.second v.second none)).add
    (currents k.third v.third none)
  have e := ((rowE k.first v.first r t u).add (rowE k.second v.second t u r)).add
    (rowE k.third v.third u r t)
  have c := ((rowC k.second v.second).add (rowC k.third v.third)).add (rowC k.first v.first)
  let l := Triangle.norm r t u
  exact (((d.scale l).add (b.scale l)).add e).add (c.scale l)

end B
namespace C
open MWZ.Window MWZ.External MWZ.ExchangeSqueezed MWZ.ExchangeGradient MWZ.ExchangeArm
variable {p : Model} {g : Action.Grad} {pot f u : Wave} {P : Bool → Wave}
    {i j s : ℝ → Vec} {R : ℝ}
def totalAt (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) : Field :=
  fun e w => partialC p B i j s e q w + partialT p B i j s q e w +
    (partialU p B i j s q false e w + partialU p B i j s q true e w +
      (partialU p B j i s q false e w + partialU p B j i s q true e w))

theorem complete (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (hr : 0<R) (c : Moving R i j s) :
    ∀ᶠ q in pos0, Inspection p (f 0) i j s q ∧
      Matched (totalAt p (f 0) i j s q)
        (ExchangeGradient.integrated p (f 0) i j s (integratedU p (f 0) i j s) q) := by
  have t {i j : ℝ → Vec} (d : Moving R i j s) :
      ∀ᶠ q in pos0, ∀ a, VacuumValue (partU p (f 0) i j s a q) := by
    apply eventually_all.mpr
    intro a
    obtain ⟨_,_,g⟩ := partU_verified h hp ha hr d (v:=p.m) rfl a
    exact g.1
  filter_upwards [all h hp ha hr c,t c,t c.swap] with q v r b
  have e (a : Bool) : Matched (partialU p (f 0) i j s q a) (partU p (f 0) i j s a q) :=
    ⟨r a,(v.2.2.1 a).2⟩
  have d (a : Bool) : Matched (partialU p (f 0) j i s q a) (partU p (f 0) j i s a q) :=
    ⟨b a,(v.2.2.2 a).2⟩
  exact ⟨v,((matched v.1).add (matched v.2.1)).add
    (((e false).add (e true)).add ((d false).add (d true)))⟩

end C
end MWZ.Orders
