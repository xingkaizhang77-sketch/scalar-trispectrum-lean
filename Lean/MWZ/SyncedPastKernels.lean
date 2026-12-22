module
public import MWZ.SyncedPastSame
import all MWZ.CommonBCMixed
/-! The actual finite-cut kernels, including both charged links,
the graph e sum, both mixed orientations and the derivative term.
The common closing-time subtraction is unchanged. -/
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

def simple (p : Model) (v : Vec) (L : Bool → Wave) (a : Bool) (b : ℝ) : Family :=
  fun θ T z => extend (L a) z * center p (mag v) a b θ T z / eta z ^ 4
def direct (p : Model) (v : Vec) (L : Bool → Wave) (N : ℂ) : Orders.Field :=
  fun θ w => drawn true (simple p v L true) θ w + drawn false (simple p v L false) θ w +
    BDOrderBC.common p N (mag v) w.2
def paired (p : Model) (v m : Vec) (a : Bool) (W : Wave) (b : ℝ) : Family :=
  fun θ T z => extend W z * line p (mag m) true a b θ T z *
    center p (mag v) a b θ T z / eta z ^ 4
def graphE (p : Model) (K : Mom) (a : Bool) (q : ℝ) :=
  paired p (Triad.ray q) (K 2) a (fun x => ∑ d : Bool, pairBase p K d a x)
def graphU (p : Model) (i j s : ℝ → Vec) (a : Bool) (q : ℝ) :=
  paired p (s q) (j q) a (currentBase p (i q) a)
def graphG (p : Model) (i j s : ℝ → Vec) (a : Bool) (q b : ℝ) : Family :=
  fun θ T z => extend (ExchangeGradient.moving p a i j q 0) z *
    center p (mag (s q)) a b θ T z

include hp ha
lemma direct_same {v : Vec} (hv : 0<mag v) (L : Bool → Wave) (N : ℂ)
    (l : ∀ d, ∃ r, Admits d r (L d) ∧ r<0) (hb : b<0) :
    Same b (direct p v L N) (tiltedDirect p v L N) := by
  have m (d : Bool) : Same b (drawn d (simple p v L d)) (bend d (directLine p v L d)) := by
    obtain ⟨r,u,hr⟩ := l d
    have t := ((static u.lift.grade).mul (soft p hv d b)).div_time 4
    apply via_extension (fits (direct_has hp ha hv u hr)) hb t (by linarith)
    intro e _ x hx
    rw [directLine,CommonRay.soft_real hp ha hv d hx hb,u.lift.real _ (hx.trans_lt hb),
      edge_eta (hx.trans_lt hb)]
    ring
  exact ((m true).add (m false)).add (const b (BDOrderBC.common p N (mag v)))

lemma paired_same {v m : Vec} (hv : 0<mag v) (hm : 0<mag m) {W : Wave}
    (l : Admits a r W) (hr : r<0) (hb : b<0) (u : Fits a (finiteBody p v m a W)) :
    Same b (drawn a (paired p v m a W)) (bend a (finiteBody p v m a W)) := by
  have t := (((static l.lift.grade).mul (leaf p hm true a b)).mul (soft p hv a b)).div_time 4
  apply via_extension u hb t (by linarith)
  intro e _ x hx
  obtain ⟨_,g⟩ := (CommonA.common_line hp ha hm true a).exists
  rw [finiteBody,CommonRay.soft_real hp ha hv a hx hb,l.lift.real _ (hx.trans_lt hb),
    edge_eta (hx.trans_lt hb),reversedAt,((g b hb).2.2 x hx).limUnder_eq]
  ring

include h
theorem e_same (l : OpenLegs K q) (hq : 0<q) (a : Bool) (hb : b<0) :
    Same b (drawn a (graphE p K a q)) (bend a (commonE p K a q)) := by
  have hv (n) : Admits a (-(mag (K 0)+mag (K 1))) (termE p K a n) :=
    ((exponential a (add_pos l.l l.m)).scale _).rmul (clock_power a n)
  have t : Admits a (-(mag (K 0)+mag (K 1))) (kernelE p K a) :=
    ((hv 0).add (hv 1)).add (hv 2)
  have v : Admits a (-(mag (K 0)+mag (K 1))) (fun x => ∑ d : Bool, pairBase p K d a x) :=
    (t.rmul (clock_power a 2)).congr (fun x hx => (pair_eq p l.l l.m a x hx).symm)
  exact paired_same hp ha (show 0<mag (Triad.ray q) by rwa [Triad.radial hq])
    l.r v (neg_lt_zero.mpr (add_pos l.l l.m)) hb ((branchB h hp ha l hq).mixed a)

theorem u_same (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q))
    (a : Bool) (hb : b<0) :
    Same b (drawn a (graphU p i j s a q)) (bend a (commonU p i j s a q)) := by
  have v : Admits a (-mag (i q)) (currentBase p (i q) a) :=
    (((exponential a hi).scale (unitU p (mag (i q)) a)).rmul (clock_power a 2)).congr
      (fun x hx => (current_eq p hi a x hx).symm)
  exact paired_same hp ha (show 0<mag (s q) by rwa [c.radial q hq])
    hj v (neg_lt_zero.mpr hi) hb ((branchC h hp ha c hq hi hj).mixed a)

open ExchangeGradient in
theorem g_same (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q))
    (a : Bool) (hb : b<0) :
    Same b (drawn a (graphG p i j s a q)) (bend a (commonG p i j s a q)) := by
  have hs : 0<mag (s q) := hq.trans_eq (c.radial q hq).symm
  have t : Admits a (-mag (i q)+ -mag (j q)) (ExchangeGradient.moving p a i j q 0) := by
    apply ((((clock a (ix p.l)).scale (MWZ.sign a * coupling p)).lmul
      (across hi hj a (scalar (i q) (j q)))).div_time 4).congr
    intro x hx
    rw [ExchangeGradient.moving,ExchangeGradient.hard_eq,Orders.damp_zero,ExchangeGradient.poly]
    ring
  apply via_extension ((branchC h hp ha c hq hi hj).gradient a) hb
    ((static t.lift.grade).mul (soft p hs a b)) (by linarith)
  intro e _ x hx
  rw [commonG,t.lift.real _ (hx.trans_lt hb),CommonRay.soft_real hp ha hs a hx hb,
    ExchangeGradient.moving,ExchangeGradient.hard_eq,ExchangeGradient.hard_eq,
    Orders.damp_zero]
  ring

theorem current_same (l : OpenLegs K q) (hq : 0<q) (o : Option Bool) (a : Bool) (hb : b<0) :
    Same b (drawn a (current p K q o a)) (bend a (commonCurrent p K q o a)) := by
  obtain ⟨r,m,t⟩ := current_tracks hp ha l hq o a b
  exact contour_same t m (.of_forall fun θ T => by
    simp only [CommonTransport.bend,(branchB h hp ha l hq).ordered o a b hb])

end MWZ.SyncedPast
