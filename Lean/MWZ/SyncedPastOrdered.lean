module
public import MWZ.SyncedPastCalc
/-! Branch-wise ordered kernels. No assumption on the relative growth of
time variables is required: each error has a decaying coefficient and the
correct rate at the same past endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

variable {U V : Family} {p : Model} {k q : ℝ} {K : Mom}
  {P : Bool → Wave}

lemma Tracks.plus (h : Tracks a r U F) (k : Tracks a r V G) :
    Tracks a r (fun θ T z => U θ T z + V θ T z) (fun z => F z + G z) :=
  ⟨h.grade.add k.grade,(h.error.plus k.error).congr (fun _ _ _ => by ring)⟩

theorem ordered_limit (p : Model) (hk : 0<k) (a : Bool) (b : ℝ) (hr : r<0)
    {H : Bool → Family} {S : Bool → Hol} (g : ∀ d, Tracks d r (H d) (S d)) :
    Tracks a (max 0 (k+r)) (fun θ T => ordered p k a (fun d => H d θ T) θ T b)
      (CommonRay.anchored p k a S b) := by
  have L := (large_mode p a hk).grade
  have M := (small_mode p a hk).grade
  have i := ((static M).mul (g a)).div_time 4
  have o := ((static (other_mode p a hk).grade).mul (g (!a))).div_time 4
  rw [zero_add] at i o
  have left := ((static L).mul (i.time.running hr)).mono (le_max_right 0 _)
  have near := ((((static L).mul (g a)).div_time 4).time.later b)
  have far := (o.time.running hr).endAt a (edge b)
  have right := (static M).mul (near.sub (far.mono (le_max_left _ _)))
  rw [zero_add] at right
  have ad := left.plus right
  apply ad.congr
  · intro θ T z
    rw [BDOrderBC.ordered, contour_eq (F:=BDOrderBC.weight (large p a k) (H (!a) θ T)) (o.time.diff θ T)]
    rfl
  intro z
  unfold CommonRay.anchored BDOrderBC.green BDOrderBC.gap BDOrderBC.tail incoming outgoing BDOrderBC.weight
  ring

open MWZ.CommonA (directLine corner)
def line (p : Model) (k : ℝ) (u a : Bool) (b : ℝ) : Family :=
  fun θ T => directLine p k u a θ T b

lemma leaf (p : Model) (hk : 0<k) (u a : Bool) (b : ℝ) :
    Tracks a 0 (line p k u a b) (corner p k u a b) := by
  have h (d : Bool) := (ordered_limit p hk d b (neg_lt_zero.mpr hk)
    (fun e => static (soft_lift p e hk).grade)).scale (pref p)
  simp only [add_neg_cancel,max_self] at h
  cases u
  · exact h a
  · exact (h (!a)).reflecting

def center (p : Model) (q : ℝ) (a : Bool) (b : ℝ) : Family :=
  fun θ T z => subtractLine p q z (line p q false a b θ T z)

lemma soft (p : Model) (hq : 0<q) (a : Bool) (b : ℝ) :
    Tracks a 0 (center p q a b) (CommonRay.softEnd p q a b) :=
  ((leaf p hq false a b).sub
    (static ((timePower a (ix (-p.l))).scale _))).scale _

/-- The deepest insertion in the charged source is evaluated at the very
same cutoff T as the outermost vertex, including graph c. -/
def drive (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (b : ℝ) (d : Bool) : Family :=
  if o.isSome then fun θ T z => extend (vel (Dyson.leg (currentT K o) d).v) z *
    line p (mag (K 1)) true d b θ T z
  else fun _ _ => extend (ExchangeCharged.source p false (ExchangeCharged.diagonal K q o)
    (currentT K o) (K 1) d)

lemma driving (hp : Physical p P) (ha : p.α ≠ 0) (l : OpenLegs K q)
    (o : Option Bool) (b : ℝ) (d : Bool) :
    Tracks d (-(currentT K o)) (drive p K q o b d) (CommonRay.chargeSource p K q o b d) := by
  unfold drive CommonRay.chargeSource CommonRay.force
  split
  · have x := (static (light_v d (l.tpos o)).tneg.lift.grade).mul (leaf p l.m true d b)
    rw [add_zero] at x
    exact x
  exact static (forces hp ha false (l.tpos o) l.m (ExchangeCharged.diagonal K q o) d).lift.grade

def current (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (b : ℝ) : Family :=
  fun θ T z => connected p K o a z (ordered p (ExchangeCharged.diagonal K q o) a
    (fun d => drive p K q o b d θ T) θ T b z) (center p q a b θ T z)

lemma current_tracks (hp : Physical p P) (ha : p.α ≠ 0) (l : OpenLegs K q)
    (hq : 0<q) (o : Option Bool) (a : Bool) (b : ℝ) :
    ∃ r, r < 0 ∧ Tracks a r (current p K q o a b) (CommonRay.native p K q o a b) := by
  have t := ordered_limit p (l.d o) a b (neg_lt_zero.mpr (l.tpos o)) (driving hp ha l o b)
  have m := ((((static (plane_bound (l.rpos o) a)).mul t).scale
    (amplitude p o.isSome a (currentR K o))).div_time 2).mul (soft p hq a b)
  refine ⟨_,?_,m⟩
  rw [add_zero,add_comm,←sub_eq_add_neg]
  exact sub_neg.mpr (max_lt (l.rpos o) (by linarith [l.out o]))

end MWZ.SyncedPast
