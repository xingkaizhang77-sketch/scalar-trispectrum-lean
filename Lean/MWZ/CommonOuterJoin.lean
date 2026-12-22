module
public import MWZ.CommonOuterSignal
public import MWZ.CommonBCLayout
/-! Restore the two contractions of (c), three cyclic placements, both
hard assignments of the squeezed mixing and the physical normalizations. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open MWZ.Attach (cycle)
open MWZ.ExchangeSingle (total)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSqueezed (Moving)
open MWZ.BoundaryAgreement Clock.Bulk.SK
variable {D : Central.Data} {X : ℝ → Mom} {i j s : ℝ → Vec} {R q r y v : ℝ}
  {K : Mom} {B : ℂ} {g : Action.Grad} {pot : Wave}

def currentRow (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) : Orders.Field :=
  fun e w => Attach.norm p * (cut (commonCurrent p K q o true) e w +
    cut (commonCurrent p K q o false) e w)
def pairRow (p : Model) (K : Mom) (q : ℝ) : Orders.Field :=
  fun e w => currentRow p K q (some true) e w + currentRow p K q (some false) e w
def neutralRow (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  fun e w => Triangle.norm r t u * (Attach.norm p * cut (commonE p K true q) e w +
    Attach.norm p * cut (commonE p K false q) e w)
def atB (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  let Y := cycle K
  let Z := cycle Y
  fun e w =>
    Triangle.norm r t u * sharedD p Z q e w +
    Triangle.norm r t u * (currentRow p K q none e w + currentRow p Y q none e w +
      currentRow p Z q none e w) +
    (neutralRow p K r t u q e w + neutralRow p Y t u r q e w + neutralRow p Z u r t q e w) +
    Triangle.norm r t u * (pairRow p Y q e w + pairRow p Z q e w + pairRow p K q e w)

def atC (p : Model) (i j s : ℝ → Vec) (q : ℝ) : Orders.Field :=
  fun e w => sharedC p i j s q e w +
    cut (fun d b x => commonG p i j s false q d b x + commonG p i j s true q d b x) e w +
    (cut (commonU p i j s false q) e w + cut (commonU p i j s true q) e w +
     (cut (commonU p j i s false q) e w + cut (commonU p j i s true q) e w))

def fourth (D : Central.Data) (p : Model) (K : Mom) (q : ℝ) :=
  atB p K (D.x/total D) (D.y/total D) (D.z/total D) q

lemma current_change (w : Placed p B K q) (o : Option Bool) :
    Change (Orders.B.row p K q o) (currentRow p K q o) 0 := by
  have j (a : Bool) := change_stable (w.currents o a).stable
  have z := ((j true).add (j false)).scale (Attach.norm p)
  rw [add_zero,mul_zero] at z
  exact z

lemma pair_change (w : Placed p B K q) :
    Change (Orders.B.cRow p K q) (pairRow p K q) 0 := by
  have j := (current_change w (some true)).add (current_change w (some false))
  rw [add_zero] at j
  exact j

lemma neutral_change (w : Placed p B K q) (r y v : ℝ) :
    Change (Orders.B.eRow p B K r y v q) (neutralRow p K r y v q) 0 := by
  have z (a : Bool) := (change_stable (w.neutral a)).scale (Attach.norm p)
  have j := ((z true).add (z false)).scale (Triangle.norm r y v)
  rw [mul_zero,add_zero,mul_zero] at j
  exact j

theorem combineB (h : Change (fun e => ExchangeDirect.partialD p B (fun _ => cycle (cycle K)) e q)
      (sharedD p (cycle (cycle K)) q) N)
    (w : Placed p B K q) (x : Placed p B (cycle K) q) (d : Placed p B (cycle (cycle K)) q)
    (r y v : ℝ) :
    Change (Orders.B.totalAt p B K r y v q) (atB p K r y v q) (Triangle.norm r y v*N) := by
  let M := Triangle.norm r y v
  have t := (((current_change w none).add (current_change x none)).add (current_change d none)).scale M
  have u := ((neutral_change w r y v).add (neutral_change x y v r)).add (neutral_change d v r y)
  have j := (((pair_change x).add (pair_change d)).add (pair_change w)).scale M
  have m := (((h.scale M).add t).add u).add j
  simp only [add_zero,mul_zero] at m
  exact m

theorem combineC (h : Change (fun e => ExchangeArm.partialC p B i j s e q)
      (sharedC p i j s q) N) (l : Bis p B i j s q) (r : Bis p B j i s q) :
    Change (Orders.C.totalAt p B i j s q) (atC p i j s q) N := by
  have t := (change_stable (l.mixed false)).add (change_stable (l.mixed true))
  have u := (change_stable (r.mixed false)).add (change_stable (r.mixed true))
  have v := (h.add (change_stable l.slope)).add (t.add u)
  simp only [add_zero] at v
  exact v

end MWZ.CommonOuter
