module
public import MWZ.CommonRayRead
public import MWZ.CommonRayVariants
/-! Restore all placements on the common real surface and on the deformed contour. -/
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

open MWZ.BDOrderA.Native (scale)
open MWZ.CommonRay (Has)
open MWZ.CommonBC MWZ.ExchangeCharged MWZ.ExchangeArm MWZ.ExchangeSqueezed


def rayCurrent (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) : Orders.Field :=
  fun e w => Attach.norm p * (bend true (commonCurrent p K q o true) e w +
    bend false (commonCurrent p K q o false) e w)
def rayPair (p : Model) (K : Mom) (q : ℝ) : Orders.Field :=
  fun e w => rayCurrent p K q (some true) e w + rayCurrent p K q (some false) e w
def rayNeutral (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  fun e w => Triangle.norm r t u * (Attach.norm p * bend true (commonE p K true q) e w +
    Attach.norm p * bend false (commonE p K false q) e w)
def rayB (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  let Y := cycle K
  let Z := cycle Y
  fun e w =>
    Triangle.norm r t u * tiltedDirect p (Triad.ray q) (fun a => lightD p a Z) (ExchangeDirect.constantAt Z) e w +
    Triangle.norm r t u * (rayCurrent p K q none e w + rayCurrent p Y q none e w +
      rayCurrent p Z q none e w) +
    (rayNeutral p K r t u q e w + rayNeutral p Y t u r q e w + rayNeutral p Z u r t q e w) +
    Triangle.norm r t u * (rayPair p Y q e w + rayPair p Z q e w + rayPair p K q e w)

def rayC (p : Model) (i j s : ℝ → Vec) (q : ℝ) : Orders.Field :=
  fun e w => tiltedDirect p (s q) (fun a => lightC p a (i q) (j q)) (normC (i q) (j q)) e w +
    (bend false (commonG p i j s false q) e w + bend true (commonG p i j s true q) e w) +
    (bend false (commonU p i j s false q) e w + bend true (commonU p i j s true q) e w +
     (bend false (commonU p j i s false q) e w + bend true (commonU p j i s true q) e w))

def rayFourth (D : Central.Data) (p : Model) (K : Mom) (q : ℝ) :=
  rayB p K (D.x/total D) (D.y/total D) (D.z/total D) q


include hp ha
lemma curve_row (l : OpenLegs K q) (hq : 0<q) (o : Option Bool) :
    Rel (currentRow p K q o) (rayCurrent p K q o) :=
  scale (BDOrderA.Native.plus (slope (CommonRay.current hp ha l hq o true))
    (slope (CommonRay.current hp ha l hq o false))) _

lemma curve_pair (l : OpenLegs K q) (hq : 0<q) :
    Rel (pairRow p K q) (rayPair p K q) :=
  BDOrderA.Native.plus (curve_row hp ha l hq (some true)) (curve_row hp ha l hq (some false))

include h
lemma curve_e (l : OpenLegs K q) (hq : 0<q) (r t u : ℝ) :
    Rel (neutralRow p K r t u q) (rayNeutral p K r t u q) :=
  scale (BDOrderA.Native.plus (scale (slope (CommonRay.rayE h hp ha l hq true)) _)
    (scale (slope (CommonRay.rayE h hp ha l hq false)) _)) _

theorem curveB (hq : 0<q) (li : OpenLegs K q) (lj : OpenLegs (cycle K) q)
    (lk : OpenLegs (cycle (cycle K)) q) (r t u : ℝ) :
    Rel (atB p K r t u q) (rayB p K r t u q) := by
  have d := direct_rel hp ha (show 0<mag (Triad.ray q) by rwa [Triad.radial hq])
    (L:=fun a => lightD p a (cycle (cycle K))) (fun a => lampD p a lk)
    (ExchangeDirect.constantAt (cycle (cycle K)))
  let m := Triangle.norm r t u
  have b₁ := BDOrderA.Native.plus (scale d m) (scale (BDOrderA.Native.plus (BDOrderA.Native.plus (curve_row hp ha li hq none)
    (curve_row hp ha lj hq none)) (curve_row hp ha lk hq none)) m)
  have b₂ := BDOrderA.Native.plus (BDOrderA.Native.plus (curve_e h hp ha li hq r t u) (curve_e h hp ha lj hq t u r))
    (curve_e h hp ha lk hq u r t)
  have b₃ := BDOrderA.Native.plus (BDOrderA.Native.plus (curve_pair hp ha lj hq) (curve_pair hp ha lk hq)) (curve_pair hp ha li hq)
  exact BDOrderA.Native.plus (BDOrderA.Native.plus b₁ b₂) (scale b₃ _)

theorem curveC (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Rel (atC p i j s q) (rayC p i j s q) := by
  have d := direct_rel hp ha (show 0<mag (s q) by rwa [c.radial q hq])
    (L:=fun a => lightC p a (i q) (j q)) (fun a => lampC p a hi hj) (normC (i q) (j q))
  have z (a) := CommonRay.rayG h hp ha c hq hi hj a
  have m (a) := slope (CommonRay.rayU h hp ha c hq hi hj a)
  have n (a) := slope (CommonRay.rayU h hp ha c.swap hq hj hi a)
  exact BDOrderA.Native.plus (BDOrderA.Native.plus d (joined (z false) (z true))) (BDOrderA.Native.plus (BDOrderA.Native.plus (m false) (m true))
    (BDOrderA.Native.plus (n false) (n true)))

end MWZ.CommonTransport
