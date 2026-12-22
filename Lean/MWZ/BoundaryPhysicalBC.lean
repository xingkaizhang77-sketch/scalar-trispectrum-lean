module
public import MWZ.BoundaryPhysicalA
public import MWZ.OrdersSum
public import MWZ.BDOrderBCFourthSignal
/-! B/C. Match the entire signed sum as a function of the two cutoffs
and of the tilt. Interior convolutions here use the iterated prescription. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryAgreement
open MWZ.Window MWZ.Spectrum MWZ.BDOrderBC
open MWZ.BDOrderA.Native (plus scale)
open MWZ.Attach (cycle)
open MWZ.ExchangeSingle (total)
open Clock.Bulk.SK
set_option maxHeartbeats 1400000
variable {p : Model} {K : Mom} {B : ℂ} {q r t u : ℝ} {i j s : ℝ → Vec}

def row (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) : Orders.Field :=
  fun θ w => Attach.norm p * (current p K q o true θ w + current p K q o false θ w)

def neutral (p : Model) (B : ℂ) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  fun θ w => Triangle.norm r t u * (Attach.norm p * neutralE p B K q true θ w +
    Attach.norm p * neutralE p B K q false θ w)

def pairC (p : Model) (K : Mom) (q : ℝ) : Orders.Field :=
  fun θ w => row p K q (some true) θ w + row p K q (some false) θ w

def four (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  let Y := cycle K
  let Z := cycle Y
  fun θ w =>
    Triangle.norm r t u * directD p p.BG Z q θ w +
    Triangle.norm r t u * (row p K q none θ w + row p Y q none θ w + row p Z q none θ w) +
    (neutral p p.BG K r t u q θ w + neutral p p.BG Y t u r q θ w + neutral p p.BG Z u r t q θ w) +
    Triangle.norm r t u * (pairC p Y q θ w + pairC p Z q θ w + pairC p K q θ w)

def three (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) : Orders.Field :=
  fun θ w => directC p B i j s q θ w + slopeC p B i j s q θ w +
    (mixC p B i j s q false θ w + mixC p B i j s q true θ w +
      (mixC p B j i s q false θ w + mixC p B j i s q true θ w))

lemma row_rel (c : AtPoint p B K q) (o : Option Bool) :
    Rel (Orders.B.row p K q o) (row p K q o) :=
  scale (plus (c.currents o true).bridge (c.currents o false).bridge) _

lemma neutral_rel (c : AtPoint p B K q) (r t u : ℝ) :
    Rel (Orders.B.eRow p B K r t u q) (neutral p B K r t u q) :=
  scale (plus (scale (c.other true).bridge _) (scale (c.other false).bridge _)) _

lemma pairC_rel (c : AtPoint p B K q) :
    Rel (Orders.B.cRow p K q) (pairC p K q) :=
  plus (row_rel c (some true)) (row_rel c (some false))

theorem four_rel (c : Fourth p p.BG K q) (r t u : ℝ) :
    Rel (Orders.B.totalAt p p.BG K r t u q) (four p K r t u q) := by
  have a := plus (scale c.direct.bridge (Triangle.norm r t u))
    (scale (plus (plus (row_rel c.first none) (row_rel c.second none))
      (row_rel c.third none)) (Triangle.norm r t u))
  have b := plus (plus (neutral_rel c.first r t u) (neutral_rel c.second t u r))
    (neutral_rel c.third u r t)
  have d := plus (plus (pairC_rel c.second) (pairC_rel c.third)) (pairC_rel c.first)
  exact plus (plus a b) (scale d _)

theorem three_rel (c : Third p B i j s q) :
    Rel (Orders.C.totalAt p B i j s q) (three p B i j s q) :=
  plus (plus c.direct.bridge c.gradient.bridge)
    (plus (plus (c.first false).bridge (c.first true).bridge)
      (plus (c.second false).bridge (c.second true).bridge))

def tiltedB (D : Central.Data) (p : Model) (K : Mom) (q : ℝ) :=
  four p K (D.x/total D) (D.y/total D) (D.z/total D) q

def realB (D : Central.Data) (p : Model) (K : Mom) (q : ℝ) :=
  Orders.B.totalAt p p.BG K (D.x/total D) (D.y/total D) (D.z/total D) q

theorem linkB {D : Central.Data} {Y : ℝ → Mom}
    (v : FourthResult D p Y)
    (b : ∀ᶠ q in pos0, Orders.Proven (realB D p (Y q) q) (limUnder pos0 (GeneralB.sum D p Y q))) :
    ∀ᶠ q in pos0, Joint (realB D p (Y q) q) (tiltedB D p (Y q) q) (valB D p Y q) := by
  filter_upwards [b,v.retract,v.details] with q a d e
  rw [d.limUnder_eq] at a
  exact of_rel (four_rel e _ _ _) a

theorem linkC {R : ℝ} (v : ThirdResult p B i j s R)
    (b : ∀ᶠ q in pos0, Orders.Proven (Orders.C.totalAt p B i j s q)
      (limUnder pos0 (ExchangeGradient.integrated p B i j s
        (ExchangeSqueezed.integratedU p B i j s) q))) :
    ∀ᶠ q in pos0, Joint (Orders.C.totalAt p B i j s q) (three p B i j s q)
      (valC p B i j s q) := by
  filter_upwards [b,v.retract,v.details] with q a d e
  rw [d.limUnder_eq] at a
  exact of_rel (three_rel e) a

end MWZ.BoundaryAgreement
