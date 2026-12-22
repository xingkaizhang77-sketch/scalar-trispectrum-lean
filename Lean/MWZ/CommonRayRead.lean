module
public import MWZ.CommonTransportSum
public import MWZ.CommonBCCurve
/-! A common observation surface on the two opposite rays.
The analytic functions are chosen from actual extensions of the cut kernels.
The local subtraction is inserted only once, after combining the two lines. -/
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

open MWZ.BDOrderA.Native (plus scale)
open MWZ.CommonRay (Has)
open MWZ.CommonBC Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.ExchangeArm MWZ.ExchangeSqueezed

open MWZ.LogPlane
variable {U V : Kernel} {d : Bool}

def extension (a : Bool) (U : Kernel) : ℝ → Hol := by
  classical
  exact if h : Has a U then h.choose else fun _ _ => 0

def bend (a : Bool) (U : Kernel) : Orders.Field :=
  fun θ w => contour a (extension a U w.2) θ w.1 w.2

lemma trace (m : Has a U) (hb : b<0) :
    Differentiable ℂ (extension a U b) ∧
    ∀ e>0, ∀ x≤b, U e b x = damping e (-x)*extension a U b (LogPlane.edge x) := by
  unfold extension
  rw [dite_eq_left m]
  exact m.choose_spec.1 b hb

lemma slope (m : Has a U) : Rel (cut U) (bend a U) := by
  unfold bend extension
  rw [dite_eq_left m]
  exact m.choose_spec.2

private lemma on_piece {F : Hol} (df : Differentiable ℂ F) {e T b : ℝ} (hb : b<0) (ht : T≤b)
    (c : ∀ x≤b, W x = damping e (-x) * F (LogPlane.edge x)) :
    IntervalIntegrable W volume T b := by
  have r : ContinuousOn LogPlane.edge (uIcc T b) := by
    rw [uIcc_of_le ht]
    exact fun _ hx => (edge_der (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  have j : Continuous (fun x : ℝ => damping e (-x)) := by unfold damping;fun_prop
  apply ContinuousOn.intervalIntegrable
  apply (j.continuousOn.mul (df.continuous.comp_continuousOn r)).congr
  rw [uIcc_of_le ht]
  exact fun x hx => c x hx.2


lemma joined (m : Has a U) (n : Has d V) :
    Rel (cut (fun e b x => U e b x + V e b x))
      (fun θ w => bend a U θ w + bend d V θ w) := by
  filter_upwards [plus (slope m) (slope n)] with θ c
  intro b hb
  obtain ⟨z,⟨M,hz,l⟩,j⟩ := c b hb
  refine ⟨z,⟨M,hz,?_⟩,j⟩
  filter_upwards [l,self_mem_nhdsWithin] with e he hE
  apply he.congr'
  filter_upwards [eventually_le_atBot b] with T hT
  exact (intervalIntegral.integral_add
      (on_piece (trace m hb).1 hb hT ((trace m hb).2 e hE))
      (on_piece (trace n hb).1 hb hT ((trace n hb).2 e hE))).symm

def directLine (p : Model) (j : Vec) (L : Bool → Wave) (a : Bool) : Kernel :=
  fun e b x => damping e (-x) * L a x * centeredAt p j a b x / (x:ℂ)^4

def tiltedDirect (p : Model) (j : Vec) (L : Bool → Wave) (N : ℂ) : Orders.Field :=
  fun θ w => bend true (directLine p j L true) θ w + bend false (directLine p j L false) θ w +
    BDOrderBC.common p N (mag j) w.2

include hp ha
lemma direct_has {v : Vec} (hi : 0<mag v) {L : Bool → Wave} (l : Admits a r (L a)) (n : r<0) :
    Has a (directLine p v L a) := by
  have y : Admits a 0 (rightMode p a (mag v)) := ⟨_,small_mode p a hi⟩
  have m := Has.atom ((l.rmul (centered hp ha hi a)).div_time 4) n
  have w := Has.atom ((l.rmul y).div_time 4) n
  apply (m.sub (w.scale (fun b => CommonBC.tail p (mag v) a b / softScale p (mag v)))).congr
  intro e _ b hb x hx
  rw [directLine,centered_eq hp ha hi a hx hb,CommonBC.correction,miss]
  ring

set_option maxHeartbeats 350000 in
theorem direct_rel {v : Vec} (hi : 0<mag v) {L : Bool → Wave}
    (l : ∀ a, ∃ r, Admits a r (L a) ∧ r<0) (N : ℂ) :
    Rel (shared p v L N) (tiltedDirect p v L N) := by
  have y (a) : Has a (directLine p v L a) := by
    obtain ⟨r,hr,n⟩ := l a
    exact direct_has hp ha hi hr n
  have he : CommonOuter.shared p v L N = fun e w =>
      cut (fun e b x => directLine p v L true e b x + directLine p v L false e b x) e w +
        BDOrderBC.common p N (mag v) w.2 := by
    funext e w
    unfold CommonOuter.shared ExchangeDirect.subtract
    simp only [Fintype.sum_bool]
    rfl
  rw [he]
  exact plus (joined (y true) (y false)) (BDOrderBC.constant (fun b => BDOrderBC.common p N (mag v) b))

end MWZ.CommonTransport
