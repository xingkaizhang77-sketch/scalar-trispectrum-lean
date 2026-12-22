module
public import MWZ.TraceEnd
/-! The direct integrals over the strip have only a difference of powers
at leading order. Both endpoints of the strip remain free. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Late
variable {v : ℝ} (l : ℝ)

def endPower (l v : ℝ) (N : ℂ) (t : ℝ) :=
  N / Clock.s (l+v) * Flux.oscill l v t

lemma shift (v : ℝ) (N : ℂ) (w : Cutoffs) :
    (w.window l v).avg (fun _ => N) = endPower l v N w.a - endPower l v N w.b := by
  have h : ∀ x ∈ uIcc w.a w.b, HasDerivAt (fun t => -endPower l v N t)
      (rhs (Bulk.power (Δ v)) (fun _ => N) (Bulk.power (ix l)) x) x := by
    intro x hx
    have g := mem_Iio.mp (negInterval w.ha w.hb hx)
    have z := ofReal_ne_zero.mpr g.ne
    have e := s_ne (l+v)
    have d : HasDerivAt (Flux.oscill l v) (Clock.s (l+v) * Flux.oscill l v x / x) x :=
      power_deriv (Clock.s (l+v)) x g
    apply (d.const_mul (N / Clock.s (l+v))).neg.congr_deriv
    rw [Flux.osc_eq _ _ g,rhs]
    field_simp
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((w.window l v).int (f:=fun _ => N) continuousOn_const)
  exact r.trans (by ring)

def rem (l v : ℝ) (N : ℂ) (F : Wave) (z : ℝ × ℝ) :=
  ∫ t in z.1..z.2, density (Bulk.power (Δ v)) (fun x => Bulk.power (ix l) x * (F x - N)) t

lemma rem_eq (v : ℝ) (N : ℂ) {F : Wave} (h : Reg F) (w : Cutoffs) :
    rem l v N F (w.a,w.b) = (w.window l v).avg F -
      (endPower l v N w.a - endPower l v N w.b) := by
  rw [← shift l v N w]
  simp only [rem,Bulk.Window.avg]
  rw [← intervalIntegral.integral_sub ((w.window l v).int h)
    ((w.window l v).int (f:=fun _ => N) continuousOn_const)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [density,Cutoffs.window,rhs]
  ring

theorem rem_small (hv : v ≠ 0) (N : ℂ) {F : Wave} (h : Reg F)
    (q : quad (fun t => F t - N)) : Tendsto (rem l v N F) two (𝓝 0) := by
  apply small
  exact SoftRetarded.density_int (free v) hv
    ((oscGood l).1.mul (h.sub continuousOn_const)) ((oscGood l).2.times q) (by norm_num)

variable (p : Model) (i j : Vec) (q b : Bool)
def contactRem (v : ℝ) := rem (Split.freq p q) v (extNorm (mag j)^2)
  ((Dyson.leg (mag j) b).f * (Dyson.leg (mag j) b).f)
def gradRem (v : ℝ) := rem (Split.freq p q) v 0
  (cross (Dyson.leg (mag j) b) (Dyson.leg (mag j) b) (scalar i j))

theorem contact_zero (hv : v ≠ 0) : Tendsto (contactRem p j q b v) two (𝓝 0) := by
  let U := leg (mag j) b
  unfold contactRem
  apply rem_small _ hv _ ((Dyson.leg (mag j) b).cf.mul (Dyson.leg (mag j) b).cf)
  rw [sq]
  exact (U.prod U).jet

theorem grad_zero (hv : v ≠ 0) : Tendsto (gradRem p i j q b v) two (𝓝 0) := by
  unfold gradRem
  apply rem_small _ hv _ (ccross _ _ _)
  let U := Dyson.leg (mag j) b
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simp
  have k : quad (vel U.v) := by simpa only [speed,U,sub_zero] using (speed (mag j) b).jet
  have f : bounded U.f := (leg (mag j) b).bd
  have g : bounded (vel U.v) := (speed (mag j) b).bd
  apply ((k.times g).add ((h.times (bmul f f)).const_mul_left (scalar i j))).neg_left.congr_left
  intro t
  simp only [Bulk.cross,InIn.contraction,vel,U]
  ring
end MWZ.Trace
