module
public import MWZ.JoinFirst
/-! At fixed initial time the contact integral is a difference of
primitives plus its explicit endpoint power. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe

open MWZ.Late
lemma primitive {v l : ℝ} (hv : v ≠ 0) (N : ℂ) {F : Wave} (h : Bulk.Reg F)
    (q : quad (fun t => F t - N))
    {z : ℂ} (r : Reads (fun w => (w.window l v).avg F + Trace.endPower l v N w.b) z) :
    First (fun w => (w.window l v).avg F + Trace.endPower l v N w.b) z := by
  let f : Wave := fun t => density (Bulk.power (Δ v)) (fun x => Bulk.power (ix l) x * (F x - N)) t
  let P : Wave := fun x => ∫ t in (-1:ℝ)..x, f t
  have i : IntervalIntegrable f volume (-1) 0 :=
    SoftRetarded.density_int (Trace.free v) hv
      ((oscGood l).1.mul (h.sub continuousOn_const)) ((oscGood l).2.times q) (by norm_num)
  have ht := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := -1)
    (b₂ := 0) (a := -1) (f := f) (μ := volume)
    (measure_singleton 0) (by norm_num;exact i)).tendsto
  have e : Tendsto P future (𝓝 (P 0)) :=
    ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)))
  have g (x : ℝ) (hx : x<0) : IntervalIntegrable f volume (-1) x :=
    ((density_cont (Trace.free v) ((oscGood l).1.mul (h.sub continuousOn_const))).mono
      (negInterval (by norm_num) hx)).intervalIntegrable
  refine additive_end (f := fun a => Trace.endPower l v N a - P a) r ?_ e
  intro w
  have m : P w.a + Trace.rem l v N F (w.a,w.b) = P w.b :=
    intervalIntegral.integral_add_adjacent_intervals (g w.a w.ha)
      ((g w.a w.ha).symm.trans (g w.b w.hb))
  rw [Trace.rem_eq l v N h w] at m
  linear_combination m

variable (p : Model) {i j : Vec} (hj : 0<mag j) (q b : Bool) {v a : ℝ}
include hj in
lemma early_contact (hv : v ≠ 0) :
    First (fun w => contact w p (mag j) q b v + ct (mag j) (Split.freq p q + v) w)
      (Moving.size (mag j) (Split.freq p q+v)*InIn.value (Split.freq p q+v) (1/4) 0 (Moving.phase b)) := by
  let U := Dyson.leg (mag j) b
  have d (w : Cutoffs) : Trace.endPower (Split.freq p q) v (extNorm (mag j)^2) w.b =
      ct (mag j) (Split.freq p q + v) w := by
    unfold Trace.endPower Flux.oscill ct
    ring
  have x := read_contact p (mag j) q b v hj
  simp_rw [← d] at x
  have z : quad (fun t => (U.f * U.f) t - extNorm (mag j)^2) := by
    rw [sq];exact ((Trace.leg (mag j) b).prod (Trace.leg (mag j) b)).jet
  apply (primitive hv _ (U.cf.mul U.cf) z x).change
  intro w _
  rw [d]
  rfl

include hj in
lemma early_gradient (hv : v ≠ 0) :
    First (Moving.grad p (mag j) q b v)
      (factor (Split.freq p q+v)*(Moving.size (mag j) (Split.freq p q+v)*
        InIn.value (Split.freq p q+v) (1/4) 0 (Moving.phase b))) := by
  let U := Dyson.leg (mag j) b
  have j0 : quad (fun t => cross U U (-U.k^2) t - 0) := by
    have h : quad (fun x => (x:ℂ)^2) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with x
      simp
    have k : quad (vel U.v) := by simpa only [Trace.speed,U,sub_zero] using (Trace.speed (mag j) b).jet
    have f : bounded U.f := (Trace.leg (mag j) b).bd
    have g : bounded (vel U.v) := (Trace.speed (mag j) b).bd
    apply ((k.times g).add ((h.times (bmul f f)).const_mul_left (-U.k^2))).neg_left.congr_left
    intro t
    simp only [Bulk.cross,InIn.contraction,vel,U]
    ring
  have x := read_grad p (mag j) q b v hj
  have r := primitive (l:=Split.freq p q) hv 0 (ccross U U (-U.k^2)) j0 (z:=_) (by
    simpa only [Trace.endPower,zero_div,zero_mul,add_zero,Moving.grad,U] using! x)
  simpa only [Trace.endPower,zero_div,zero_mul,add_zero,Moving.grad,U] using! r
end MWZ.Join
