module
public import MWZ.TracePower
/-! Sum the three direct contributions and the four mixing assignments
at the earlier hard scale before taking the late limit. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q b : Bool) {t v : ℝ}

def sumMix (ht : t < 0) (v : ℝ) :=
  Order.rest w p hj q true b v ht + Order.rest w p hj q false b v ht

def whole (ht : t < 0) (v : ℝ) :=
  MWZ.sign b * triplet (restrictTo t w.b ht w.hb) p i j q b v + localCT p j q true v w -
    I * multiplier p * (sumMix w p hj q b ht v + sumMix w p hi q b ht v)

set_option maxHeartbeats 1200000 in
theorem all7 (ht : t < 0) :
    (∑ x : Order.Tag, Order.clean w p i j q x b t) =
      ∑ u : Bool, Order.basis p u t * whole w p hi hj q b ht (index p.m u) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    Order.clean,Order.directEnd,Order.mixEnd,dite_eq_left ht,dite_eq_left hi,dite_eq_left hj,
    Option.some_ne_none,ite_true,ite_false,whole,triplet,sumMix]
  ring

lemma oneMix (ht : t < 0) (v : ℝ) (y : Bool) :
    Order.rest w p hj q y b v ht =
      part p hj q y b w.ha v (t,w.b) +
       pinch (Δ v) (Flux.amount p (mag j) q y v * Flux.oscill (Split.freq p q) v w.b) := by
  have e : t < 0 ∧ w.b < 0 := ⟨ht,w.hb⟩
  simp only [part,dite_eq_left e,sub_add_cancel]
  rfl

def finite {a : ℝ} (ha : a < (0:ℝ)) (v : ℝ) (z : ℝ × ℝ) :=
  I * (plainCoef p * contactRem p j q b v z + gradCoef p q * gradRem p i j q b v z)
    - I * multiplier p * ((part p hj q true b ha v z + part p hj q false b ha v z) +
      (part p hi q true b ha v z + part p hi q false b ha v z))

def simple (p : Model) (k : ℝ) (q : Bool) (v t : ℝ) :=
  I * plainCoef p * endPower (Split.freq p q) v (extNorm k^2) t

include hj in
lemma simple_eq (eq : mag i = mag j) (ht : t ≤ w.b) (v : ℝ) :
    let r := restrictTo t w.b (ht.trans_lt w.hb) w.hb
    MWZ.sign b * triplet r p i j q b v =
      I * (plainCoef p * contactRem p j q b v (t,w.b) +
        gradCoef p q * gradRem p i j q b v (t,w.b)) +
      simple p (mag j) q v t - simple p (mag j) q v w.b := by
  let r := restrictTo t w.b (ht.trans_lt w.hb) w.hb
  have f := rem_eq (Split.freq p q) v (extNorm (mag j)^2)
    ((Dyson.leg (mag j) b).cf.mul (Dyson.leg (mag j) b).cf) r
  have g := rem_eq (Split.freq p q) v 0 (ccross (Dyson.leg (mag j) b)
    (Dyson.leg (mag j) b) (scalar i j)) r
  change contactRem p j q b v (t,w.b) = contact r p (mag j) q b v - _ at f
  change gradRem p i j q b v (t,w.b) = Split.gradient r p i j q b v - _ at g
  dsimp only
  rw [direct_three r p ht hj eq,f,g]
  simp only [endPower,simple,r,restrictTo,zero_div,zero_mul]
  cases b <;> simp [MWZ.sign] <;> ring

set_option maxHeartbeats 1500000 in
theorem separate (eq : mag i = mag j) (ht : t ≤ w.b) (hv : v^2 = p.m^2) :
    whole w p hi hj q b (ht.trans_lt w.hb) v =
      simple p (mag j) q v t + finite p hi hj q b w.ha v (t,w.b) := by
  have e : I * plainCoef p * endPower (Split.freq p q) v (extNorm (mag j)^2) w.b =
      Flux.leading p (mag j) q w.b true v := (lead_eq p _ _ hv w.b).symm
  rw [whole,simple_eq w p hj q b eq ht v]
  simp only [sumMix,oneMix w p hj,oneMix w p hi,finite,simple,e,eq,localCT,ct,
    Flux.leading,Flux.lead,Moving.phase,MWZ.sign,ite_true,Split.endpoint,Flux.oscill,pinch]
  ring
end MWZ.Trace
