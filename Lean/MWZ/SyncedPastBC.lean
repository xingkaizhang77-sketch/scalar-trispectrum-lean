module
public import MWZ.SyncedPastKernels
/-! Full B and C sums at a common lower end on the two branches.
The same T occurs even in graph c's innermost source. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

open MWZ.CommonBC MWZ.CommonTransport MWZ.CommonEnd MWZ.ExchangeBox
open MWZ.Attach (cycle)
open MWZ.ExchangeSqueezed (Moving)
variable {p : Model} {P : Bool → Wave} {K : Mom}
  {g : Action.Grad} {pot f u : Wave} {R q : ℝ} {i j s : ℝ → Vec}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)

open MWZ.ExchangeArm MWZ.ExchangeSqueezed Clock.Bulk.SK
open MWZ.ExchangeSingle (total)
open MWZ.GeneralB (frame)

def row (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) : Orders.Field :=
  fun θ w => Attach.norm p * (drawn true (current p K q o true) θ w +
    drawn false (current p K q o false) θ w)
def pair (p : Model) (K : Mom) (q : ℝ) : Orders.Field :=
  fun θ w => row p K q (some true) θ w + row p K q (some false) θ w
def neutral (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  fun θ w => Triangle.norm r t u * (Attach.norm p * drawn true (graphE p K true q) θ w +
    Attach.norm p * drawn false (graphE p K false q) θ w)

def single (p : Model) (K : Mom) (r t u q : ℝ) : Orders.Field :=
  let Y := cycle K
  let Z := cycle Y
  fun θ w =>
    Triangle.norm r t u * direct p (Triad.ray q) (fun a => lightD p a Z) (ExchangeDirect.constantAt Z) θ w +
    Triangle.norm r t u * (row p K q none θ w + row p Y q none θ w + row p Z q none θ w) +
    (neutral p K r t u q θ w + neutral p Y t u r q θ w + neutral p Z u r t q θ w) +
    Triangle.norm r t u * (pair p Y q θ w + pair p Z q θ w + pair p K q θ w)

def fourth (D : Central.Data) (p : Model) (K : Mom) (q : ℝ) :=
  single p K (D.x/total D) (D.y/total D) (D.z/total D) q

def squeezed (p : Model) (i j s : ℝ → Vec) (q : ℝ) : Orders.Field :=
  fun θ w => direct p (s q) (fun a => lightC p a (i q) (j q)) (normC (i q) (j q)) θ w +
    (drawn false (graphG p i j s false q) θ w + drawn true (graphG p i j s true q) θ w) +
    (drawn false (graphU p i j s false q) θ w + drawn true (graphU p i j s true q) θ w +
     (drawn false (graphU p j i s false q) θ w + drawn true (graphU p j i s true q) θ w))

include h hp ha
lemma row_same (l : OpenLegs K q) (hq : 0<q) (o : Option Bool) (hb : b<0) :
    Same b (row p K q o) (rayCurrent p K q o) :=
  ((current_same h hp ha l hq o true hb).add (current_same h hp ha l hq o false hb)).scale _

lemma pair_same (l : OpenLegs K q) (hq : 0<q) (hb : b<0) :
    Same b (pair p K q) (rayPair p K q) :=
  (row_same h hp ha l hq (some true) hb).add (row_same h hp ha l hq (some false) hb)

lemma neutral_same (l : OpenLegs K q) (hq : 0<q) (hb : b<0) (r t u : ℝ) :
    Same b (neutral p K r t u q) (rayNeutral p K r t u q) :=
  (((e_same h hp ha l hq true hb).scale (Attach.norm p)).add
    ((e_same h hp ha l hq false hb).scale (Attach.norm p))).scale (Triangle.norm r t u)

theorem single_same (hq : 0<q) (li : OpenLegs K q) (lj : OpenLegs (cycle K) q)
    (lk : OpenLegs (cycle (cycle K)) q) (r t u : ℝ) (hb : b<0) :
    Same b (single p K r t u q) (rayB p K r t u q) := by
  have d := direct_same hp ha (show 0<mag (Triad.ray q) by rwa [Triad.radial hq])
    (fun a => lightD p a (cycle (cycle K))) (ExchangeDirect.constantAt (cycle (cycle K)))
    (fun a => lampD p a lk) hb
  let m := Triangle.norm r t u
  have b₁ := (d.scale m).add ((((row_same h hp ha li hq none hb).add
    (row_same h hp ha lj hq none hb)).add (row_same h hp ha lk hq none hb)).scale m)
  have b₂ := ((neutral_same h hp ha li hq hb r t u).add (neutral_same h hp ha lj hq hb t u r)).add
    (neutral_same h hp ha lk hq hb u r t)
  have b₃ := ((pair_same h hp ha lj hq hb).add (pair_same h hp ha lk hq hb)).add
    (pair_same h hp ha li hq hb)
  exact (b₁.add b₂).add (b₃.scale m)

theorem squeezed_same (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q))
    (hb : b<0) : Same b (squeezed p i j s q) (rayC p i j s q) := by
  have d := direct_same hp ha (show 0<mag (s q) by rwa [c.radial q hq])
    (fun a => lightC p a (i q) (j q)) (normC (i q) (j q)) (fun a => lampC p a hi hj) hb
  have z (a) := g_same h hp ha c hq hi hj a hb
  have m (a) := u_same h hp ha c hq hi hj a hb
  have n (a) := u_same h hp ha c.swap hq hj hi a hb
  exact (d.add ((z false).add (z true))).add (((m false).add (m true)).add ((n false).add (n true)))

end MWZ.SyncedPast
