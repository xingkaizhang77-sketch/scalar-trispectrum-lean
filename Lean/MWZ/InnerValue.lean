module
public import MWZ.InnerPacket
/-! Fixed nonzero attachment times on both signs of the SK contour. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

variable {v t : ℝ}
variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q y b : Bool) {a : ℝ}
lemma inner (ha : a<0) (hv : v≠0) (ht : t<0) :
    has (fun d => Trace.inner p hj q y b ha v (t,d)) := by
  have g : complete (Trace.packet p hj q y ha) :=
    complete_line (vacuumAt p hj).kernel _ ha _ _ _ _
  refine (packet hv ht (Trace.speed (mag j) b) (Split.freq p q) _ b g).same ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have e : (t,d).1 < 0 ∧ (t,d).2 < 0 := ⟨ht,hd⟩
  rw [Trace.inner,dite_eq_left e,subIntegral]
  apply intervalIntegral.integral_congr
  intro x hx
  have h := mem_Iio.mp (negInterval e.1 e.2 hx)
  have u := ofReal_ne_zero.mpr h.ne
  unfold lhs
  rw [Trace.hard_eq p hj q y b ha e.2 h]
  simp only [Trace.form,density,Trace.speed,vel]
  field_simp

lemma part (ha : a<0) (hv : v^2=p.m^2) (ht : t<0) :
    has (fun d => Trace.part p hj q y b ha v (t,d)) := by
  have st := (Flux.last_value p hj q y ha hv false).neg.div_const (2*Δ v)
  apply ((has.sub (f:=fun d => -(Flux.movingEnd p hj q y a ha false v d - Flux.amount p (mag j) q y v * Flux.oscill (Split.freq p q) v d) / (2*Δ v))
    ⟨_,st⟩ (inner p hj q y b ha (Trace.nz p hv) ht))).same
  filter_upwards [self_mem_nhdsWithin] with d hd
  have e : (t,d).1 < 0 ∧ (t,d).2 < 0 := ⟨ht,hd⟩
  simp only [Trace.part,Trace.inner,dite_eq_left e,sub_eq _ p hj _ _ _ hv,
    Flux.movingEnd,dite_eq_left (show d<0 from hd),Order.rest,Flux.contactRest,Flux.turnRest,pinch,restrictTo]
  ring
lemma rem (l : ℝ) (hv : v ≠ 0) (ht : t<0) (N : ℂ) {F : Wave} (h : Reg F)
    (q : quad (fun x => F x - N)) : has (fun d => Trace.rem l v N F (t,d)) :=
  plain ht (SoftRetarded.density_int (Trace.free v) hv
    ((oscGood l).1.mul (h.sub continuousOn_const)) ((oscGood l).2.times q) ht)

lemma direct (hv : v≠0) (ht : t<0) : has (fun d => Trace.contactRem p j q b v (t,d)) := by
  let U := Trace.leg (mag j) b
  unfold Trace.contactRem
  apply rem _ hv ht _ ((Dyson.leg (mag j) b).cf.mul (Dyson.leg (mag j) b).cf)
  rw [sq]
  exact (U.prod U).jet
lemma grad (hv : v≠0) (ht : t<0) : has (fun d => Trace.gradRem p i j q b v (t,d)) := by
  unfold Trace.gradRem
  apply rem _ hv ht _ (ccross _ _ _)
  let U := Dyson.leg (mag j) b
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simp
  have k : quad (vel U.v) := by simpa only [Trace.speed,U,sub_zero] using (Trace.speed (mag j) b).jet
  have f : bounded U.f := (Trace.leg (mag j) b).bd
  have g : bounded (vel U.v) := (Trace.speed (mag j) b).bd
  apply ((k.times g).add ((h.times (bmul f f)).const_mul_left (scalar i j))).neg_left.congr_left
  intro t
  simp only [Bulk.cross,InIn.contraction,vel,U]
  ring


lemma finite (ha : a<0) (hv : v^2=p.m^2) (ht : t<0) :
    has (fun d => Trace.finite p hi hj q b ha v (t,d)) := by
  have n := Trace.nz p hv
  have f := (direct p (j:=j) q b n ht).scale (plainCoef p)
  have g := (grad p (i:=i) (j:=j) q b n ht).scale (gradCoef p q)
  have k (j : Vec) (hj : 0<mag j) := (part p hj q true b ha hv ht).add (part p hj q false b ha hv ht)
  exact ((f.add g).scale I).sub (((k _ hj).add (k _ hi)).scale (I * multiplier p))
lemma small (ha : a<0) (ht : t<0) :
    has (fun d => Trace.smallPart p hi hj q b ha (t,d)) := by
  have r (u : Bool) := ((finite p hi hj q b ha (Flux.index_sq u p) ht).sub
    (constant (Flux.atStart p hj q a true (index p.m u)))).scale (Order.basis p u t)
  simp only [Trace.smallPart,Fintype.sum_bool]
  exact (r true).add (r false)
lemma value (ha : a<0) {h : ℝ} (hh : 0<h) (ht : t<0) :
    has (fun d => Even.val p q hi hj ha (h,d) b t) := by
  have m := ((small p hi hj q b ha (mul_neg_of_pos_of_neg hh ht)).out.comp
    (show Tendsto (fun d => h*d) future future from by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show Tendsto (fun d : ℝ => d) future (𝓝 0) from nhdsWithin_le_nhds).const_mul h
      · filter_upwards [self_mem_nhdsWithin] with d hd using mul_neg_of_pos_of_neg hh hd)).div_const
        ((h:ℂ)^(3/2:ℂ))
  refine ⟨_,m.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  simp only [Function.comp_apply,Even.val,Mean.normalized,Wedge.window_eq ha (show d<0 from hd)]
  rfl
end MWZ.Inner
