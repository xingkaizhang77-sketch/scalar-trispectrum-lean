module
public import MWZ.OrderDirect
/-! A representative with no common closing flux. The traces at
coincident times and the remaining branch difference are explicit. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving
variable (w : Cutoffs) (p : Model) {i j : Vec} (hj : 0 < mag j)
  (q y b : Bool) {t : ℝ}

def rest (q y b : Bool) (v : ℝ) (ht : t < 0) :=
  Flux.contactRest w p hj q y b v ht - Flux.turnRest w p hj q y b v

lemma tail_eq (ht : t ∈ Icc w.a w.b) (u : Bool) :
    let v := index p.m u
    basis p u t * (subIntegral w p hj q y b v (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) -
        pinch (Δ v) (last p j q y v w)) =
      -(basis p u t * rest w p hj q y b v (ht.2.trans_lt w.hb)) := by
  dsimp only
  rw [sub_eq w p hj q y b (Flux.index_sq u p)]
  simp only [rest,Flux.contactRest,Flux.turnRest,last,dite_eq_left hj,restrictTo,pinch]
  ring

def mixEnd (j : Vec) (q y b : Bool) (t : ℝ) :=
  if h : 0 < mag j then
    if ht : t < 0 then
      -I * multiplier p * ∑ u : Bool, basis p u t * rest w p h q y b (index p.m u) ht
    else 0
  else 0

include hj in
theorem clean_mix (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) :
    act w p.m (Split.mixed p i j q y) 0 b t -
      (∑ u : Bool, (deltaWeight p.m 1 u u * (-Moving.phase true * multiplier p *
      pinch (Δ (index p.m u)) (last p j q y (index p.m u) w))) *
        Bulk.power (Δ (index p.m (!u))) t) = mixEnd w p j q y b t := by
  rw [act_power w p hj q y b ht eq,mixEnd,dite_eq_left hj,dite_eq_left (ht.2.trans_lt w.hb)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := tail_eq w p hj q y b ht u
  dsimp only at h
  rw [show -I * multiplier p * (basis p u t * rest w p hj q y b (index p.m u) (ht.2.trans_lt w.hb)) =
      I * multiplier p * -(basis p u t * rest w p hj q y b (index p.m u) (ht.2.trans_lt w.hb)) by ring,← h]
  simp only [basis,Moving.phase,MWZ.sign,ite_true,Flux.index_not]
  ring

def directEnd (i j : Vec) (q : Bool) (x : Option Bool) (b : Bool) (t : ℝ) :=
  if ht : t < 0 then ∑ u : Bool, basis p u t *
    (MWZ.sign b * Split.moment (restrictTo t w.b ht w.hb)
      (Split.direct p i j q x) 0 (index p.m u) ![b] +
        if x = none then localCT p j q true (index p.m u) w else 0)
  else 0

def clean (i j : Vec) (q : Bool) : Tag → Bool → Wave
  | .inl x => directEnd w p i j q x
  | .inr (false,y) => mixEnd w p j q y
  | .inr (true,y) => mixEnd w p i q y

include hj in
theorem at_time (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) (x : Tag) :
    inside w p i j q x b t - field w p i j q x b t = clean w p i j q x b t := by
  rcases x with x|⟨_|_,y⟩
  · simp only [inside,direct_power w p i j q b x ht,field,clean,directEnd,
      dite_eq_left (ht.2.trans_lt w.hb),Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases x <;> simp [side,basis,Flux.index_not] <;> ring
  · exact clean_mix w p hj q y b ht eq
  · exact clean_mix w p (eq.symm ▸ hj) q y b ht eq.symm

lemma against_congr {n : ℕ} (G : Weight n) (r : Fin n) {A B : Bool → Wave}
    (eq : ∀ b t, t ∈ Icc w.a w.b → A b t = B b t) :
    against w G r A = against w G r B := by
  refine Finset.sum_congr rfl fun b _ => ?_
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [eq _ _ (ht r (mem_univ _))]

def orderedRest (K : Mom) := entry w p K (clean w p (K 0) (K 1))

theorem result {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    (eq : mag (K 0) = mag (K 1)) :
    entry w p K (adjusted w p K) = orderedRest w p K := by
  rw [orderedRest,entry,entry]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have h (b : Bool) (t : ℝ) (ht : t ∈ Icc w.a w.b) :
      adjusted w p K a x b t = clean w p (K 0) (K 1) a x b t :=
    at_time w p (hd.trans_le (hk 1 (by decide)).1) a b ht eq x
  rcases z with c|⟨_|_,y⟩ <;> apply against_congr w _ _ h
end MWZ.Order
