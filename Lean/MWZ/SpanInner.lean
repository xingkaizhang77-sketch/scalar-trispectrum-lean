module
public import MWZ.SpanControl
/-! The full mixed line against the time derivative of an external leg. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.Trace
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool) {a v : ℝ}

lemma packet_bound (ha : a < 0) (hv : v ≠ 0) (U : Q 0) (l : ℝ) (P : Packet) :
    Bd a (fun z => ∫ t in z.1..z.2, form v U l P b z.2 t) := by
  induction P with
  | atom B F G =>
    have h := moving ha (atom hv U l (if b then F else G) ha)
    have hb : Bd a (fun x => B.f x.2) := B.bd.comp_tendsto snd
    have r := hb.mul h
    simp only [one_mul] at r
    apply r.congr_left
    intro z
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [form,density,Packet.atSK]
    ring
  | join P Q hp hq =>
    refine (hp.add hq).congr' ?_ EventuallyEq.rfl
    filter_upwards [fst,snd.eventually self_mem_nhdsWithin] with z x d
    rw [← intervalIntegral.integral_add (closed (v := v) U l P b z.2 x.2 d)
      (closed (v := v) U l Q b z.2 x.2 d)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [form,density,Packet.atSK]
    ring

lemma bounded_inner (ha : a < 0) (hv : v ≠ 0) :
    Bd a (Trace.inner p hj q y b ha v) := by
  refine (packet_bound b ha hv (Trace.speed (mag j) b) (Split.freq p q)
    (Trace.packet p hj q y ha)).congr' ?_ EventuallyEq.rfl
  filter_upwards [fst,snd.eventually self_mem_nhdsWithin] with z x d
  have e : z.1 < 0 ∧ z.2 < 0 := ⟨x.2,d⟩
  rw [Trace.inner,dite_eq_left e,subIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  have h := mem_Iio.mp (negInterval e.1 e.2 ht)
  have u := ofReal_ne_zero.mpr h.ne
  unfold lhs
  rw [hard_eq p hj q y b ha e.2 h]
  simp only [form,density,Trace.speed,vel]
  field_simp

theorem bounded_part (ha : a < 0) (hv : v^2=p.m^2) :
    Bd a (Trace.part p hj q y b ha v) := by
  have st := (((Flux.last_value p hj q y ha hv false).comp
    (snd (a := a))).neg.div_const (2*Δ v)).isBigO_one ℝ
  refine (st.sub (bounded_inner p hj q y b ha (nz p hv))).congr' ?_ EventuallyEq.rfl
  filter_upwards [fst,snd.eventually self_mem_nhdsWithin] with z x d
  have e : z.1 < 0 ∧ z.2 < 0 := ⟨x.2,d⟩
  simp only [Function.comp_apply,Trace.part,Trace.inner,dite_eq_left e,sub_eq _ p hj _ _ _ hv,
    Flux.movingEnd,dite_eq_left e.2,Order.rest,Flux.contactRest,Flux.turnRest,pinch,restrictTo]
  ring

variable {i : Vec} (hi : 0 < mag i)
theorem bounded_finite (ha : a < 0) (hv : v^2=p.m^2) :
    Bd a (Trace.finite p hi hj q b ha v) := by
  have n := nz p hv
  have h := (((contact_bound p j q b ha n).const_mul_left (plainCoef p)).add
    ((grad_bound p i j q b ha n).const_mul_left (gradCoef p q))).const_mul_left I
  have g (k : Vec) (hk : 0 < mag k) :=
    (bounded_part p hk q true b ha hv).add (bounded_part p hk q false b ha hv)
  exact h.sub (((g j hj).add (g i hi)).const_mul_left (I * multiplier p))
end MWZ.Span
