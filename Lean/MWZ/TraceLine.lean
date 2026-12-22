module
public import MWZ.OrderResult
public import MWZ.RotSK
/-! Separate the two time arguments of the hard SK convolution. The
attachment time and the shared endpoint need not approach zero together. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Late
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool) {a : ℝ}

def leg (k : ℝ) (b : Bool) : Q (extNorm k) :=
  let U := Dyson.leg k b
  have h : quad (fun t => U.f t - extNorm k) :=
    (light_jet k (Dyson.branchSign b) (extNorm k) (Dyson.branch_sq b)).value
  ⟨⟨U.f,U.cf,by
    have r := (qEdge h).bd.add (bconst (extNorm k))
    simpa only [sub_add_cancel] using r⟩, h⟩

def speed (k : ℝ) (b : Bool) : Q 0 :=
  let U := Dyson.leg k b
  have h : quad (vel U.v) := by
    apply (light_jet k (Dyson.branchSign b) (extNorm k) (Dyson.branch_sq b)).slope.neg_left.congr_left
    intro x
    simp only [vel,Bulk.logDeriv,U,Dyson.leg,Bulk.external,neg_mul]
  ⟨⟨vel U.v,cvel U.cv,(qEdge h).bd⟩,by simpa using h⟩

def input (k : ℝ) (y b : Bool) : Q (if y then 0 else extNorm k) :=
  match y with
  | true => speed k b
  | false => leg k b

def packet (ha : a < 0) :=
  MWZ.Late.line (vacuumAt p hj).kernel (Action.mu_pos p.principal).ne' ha
    (Split.freq p q) (fixed (srcCoef p q y)) (input (mag j) y true) (input (mag j) y false)

lemma src (k : ℝ) (b : Bool) :
    Split.source p k q y b =
      fun t => srcCoef p q y * modulate (Split.freq p q) (input k y b) t := by
  cases y <;> rfl

theorem hard_eq (ha : a < 0) {d t : ℝ} (hd : d < 0) (ht : t < 0) :
    (hard (restrictTo a d ha hd) p hj q y b).f t =
      Bulk.power (ix (Split.freq p q)) t * (packet p hj q y ha).atSK b d t := by
  let L := (vacuumAt p hj).kernel
  let w := restrictTo a d ha hd
  let l := Split.freq p q
  let F := Split.source p (mag j) q y
  have c := SoftRetarded.from_ordered L (w.window 0 p.m)
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  have f : Bulk.power (ix (-l)) t * (hard w p hj q y b).f t =
      sk L a l (F true) (F false) b d t := by
    cases b
    · exact congrArg (fun f : Wave => Bulk.power (ix (-l)) t * f t) c.2
    · exact congrArg (fun f : Wave => Bulk.power (ix (-l)) t * f t) c.1
  have inv : Bulk.power (ix l) t * Bulk.power (ix (-l)) t = 1 := by
    rw [Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
    simp [ix]
  have z : (packet p hj q y ha).atSK b d t = sk L a l (F true) (F false) b d t := by
    rw [packet,line_sk L (Action.mu_pos p.principal).ne' ha l (fixed (srcCoef p q y)) (input (mag j) y true) (input (mag j) y false) b hd ht]
    simp only [F,src,sk_scale]
    rfl
  rw [z,← f,← mul_assoc,inv,one_mul]
end MWZ.Trace
