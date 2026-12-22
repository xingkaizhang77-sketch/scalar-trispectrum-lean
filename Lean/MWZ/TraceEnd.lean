module
public import MWZ.TraceSmall
/-! Joint late limit of the ordered mixing remainder. Both time arguments
vary. Initial time a is still arbitrary but fixed. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool) {a v : ℝ}

def inner (ha : a < 0) (v : ℝ) (z : ℝ × ℝ) :=
  if h : z.1 < 0 ∧ z.2 < 0 then
    subIntegral (restrictTo a z.2 ha h.2) p hj q y b v (restrictTo z.1 z.2 h.1 h.2)
  else 0

theorem inner_zero (ha : a < 0) (hv : v ≠ 0) :
    Tendsto (inner p hj q y b ha v) two (𝓝 0) := by
  apply (vanish hv (speed (mag j) b) (Split.freq p q) (packet p hj q y ha) b).congr'
  filter_upwards [left.eventually self_mem_nhdsWithin,right.eventually self_mem_nhdsWithin]
    with z x d
  have e : z.1 < 0 ∧ z.2 < 0 := ⟨x,d⟩
  rw [inner,dite_eq_left e,subIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  have h := mem_Iio.mp (negInterval e.1 e.2 ht)
  have u := ofReal_ne_zero.mpr h.ne
  unfold lhs
  rw [hard_eq p hj q y b ha e.2 h]
  simp only [form,density,speed,vel]
  field_simp

def part (ha : a < 0) (v : ℝ) (z : ℝ × ℝ) :=
  if h : z.1 < 0 ∧ z.2 < 0 then
    Order.rest (restrictTo a z.2 ha h.2) p hj q y b v h.1 -
      pinch (Δ v) (Flux.amount p (mag j) q y v * Flux.oscill (Split.freq p q) v z.2)
  else 0

lemma nz (hv : v^2 = p.m^2) : v ≠ 0 := by
  have h : 0 < p.m := Action.mu_pos p.principal
  intro z
  nlinarith

theorem part_value (ha : a < 0) (hv : v^2=p.m^2) :
    Tendsto (part p hj q y b ha v) two (𝓝 (pinch (Δ v) (Flux.value p hj q y a v))) := by
  have st := ((Flux.last_value p hj q y ha hv false).comp right).neg.div_const (2*Δ v)
  have h := st.sub (inner_zero p hj q y b ha (nz p hv))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [left.eventually self_mem_nhdsWithin,right.eventually self_mem_nhdsWithin]
    with z x d
  have e : z.1 < 0 ∧ z.2 < 0 := ⟨x,d⟩
  simp only [Function.comp_apply,part,inner,dite_eq_left e,sub_eq _ p hj _ _ _ hv,
    Flux.movingEnd,dite_eq_left e.2,Order.rest,Flux.contactRest,Flux.turnRest,pinch,restrictTo]
  ring

theorem both (ha : a < 0) (hv : v^2=p.m^2) :
    Tendsto (fun z => part p hj q true b ha v z + part p hj q false b ha v z) two
      (𝓝 (pinch (Δ v) (Flux.value p hj q true a v + Flux.value p hj q false a v))) := by
  have h := (part_value p hj q true b ha hv).add (part_value p hj q false b ha hv)
  rw [show pinch (Δ v) (Flux.value p hj q true a v + Flux.value p hj q false a v) =
      pinch (Δ v) (Flux.value p hj q true a v) + pinch (Δ v) (Flux.value p hj q false a v)
    by unfold pinch;ring]
  exact h
end MWZ.Trace
