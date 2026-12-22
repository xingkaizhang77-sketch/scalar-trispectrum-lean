module
public import MWZ.BDOrderATurn
import all MWZ.OrdersOpening

/-! Keep the second terminal argument frozen at an arbitrary negative b.
The early coefficient has a b-independent oscillatory part and a
separate endpoint correction. Each has zero Abel reading. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Moving MWZ.Window MWZ.Window.Split MWZ.Orders
set_option maxHeartbeats 550000
variable {r m s b : ℝ} {u du f df : Wave}

lemma pinned (p : Model) (q y : Bool) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hf : Free r (Δ m) f df) {z : ℝ} (k : BDData r z f df)
    (hr : 0<r) (hs : s^2=1) (hm : m≠0) (hb : b<0) :
    Stable (fun w => Moving.sample m r s u du (Moving.coeff p r q y m f df) (pin b hb w)) 0 := by
  have j := moving_coeff p q y hf k hm
  let c := Moving.coeff p r q y m f df 1 b - Moving.coeff p r q y m f df 1 0
  have h := (with_mod j hu bd hr hs hm).add ((Orders.pure hu bd hr hs hm).scale c)
  rw [mul_zero,add_zero] at h
  apply h.congr
  intro w _
  simp only [Moving.sample,pin]
  rw [apart p q y hf k hm _ _ (neg_pos.mpr w.ha) hb]
  unfold c; ring

variable (p : Model) {j : Vec} (hj : 0<mag j) (q y : Bool) {v : ℝ} (hv : v^2=p.m^2)
include hv hj
lemma initial (a : Bool) (hb : b<0) :
    Stable (fun w => boundary (pin b hb w) p hj q y a v w.a) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := Moving.ne p hv
  cases a
  · have u := (pinned p q y V.free V.posData V.negative V.negData hj (by norm_num) hn hb).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.congr
    intro w _
    obtain ⟨_,_,a,c⟩ := start_data p hj q y hv (pin b hb w)
    have z := Initial.flux_eq (m := v) (mag j) 1 (by norm_num) V.u V.du
      (Split.hard (pin b hb w) p hj q y false).f (Split.hard (pin b hb w) p hj q y false).v
        (extNorm (mag j)) _ w.ha a c
    simp only [ofReal_one] at z
    change Clock.flux _ _ (external (mag j) 1 (by norm_num)).f (external (mag j) 1 (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) 1 (by norm_num)) = light (mag j) 1 (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc,pin]
  · have u := (pinned p q y V.negative V.negData V.free V.posData hj (by norm_num) hn hb).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.congr
    intro w _
    obtain ⟨a,c,_,_⟩ := start_data p hj q y hv (pin b hb w)
    have z := Initial.flux_eq (m := v) (mag j) (-1) (by norm_num) V.v V.dv
      (Split.hard (pin b hb w) p hj q y true).f (Split.hard (pin b hb w) p hj q y true).v
        (extNorm (mag j)) _ w.ha a c
    simp only [ofReal_neg,ofReal_one] at z
    change Clock.flux _ _ (external (mag j) (-1) (by norm_num)).f (external (mag j) (-1) (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) (-1) (by norm_num)) = light (mag j) (-1) (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc,pin]

def Frozen (F : Cutoffs → ℂ) (hb : b<0) (x : ℂ) :=
  ∃ G, Stable G x ∧ ∀ w : Cutoffs, w.a≤b → G w = F (pin b hb w)

variable {F : Cutoffs → ℂ} {c d : ℂ}
omit hv hj in
theorem frozenOrdinary (hb : b<0) (g : Stable F c)
    (l : Tendsto (fun T => Tilt.sampled F (T,b)) atBot (𝓝 d)) : Frozen F hb d := by
  let f := fun t : ℝ => sampleAt F (-b) (max t (-b))
  have v : Continuous f := (g.reg (-b) (neg_pos.mpr hb)).comp_continuous
    (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have u : AtZero f := ⟨v.continuousOn,
    (continuous_ofReal.mul v).intervalIntegrable _ _⟩
  have p : Tendsto f atTop (𝓝 d) := by
    apply (l.comp tendsto_neg_atTop_atBot).congr'
    filter_upwards [eventually_ge_atTop (-b)] with T hT
    have y := (neg_pos.mpr hb).trans_le hT
    simp only [f,Function.comp_apply,Tilt.sampled,max_eq_left hT,sampleAt,
      dite_eq_left (And.intro (neg_pos.mpr hb) y),neg_neg,
      dite_eq_left (And.intro (neg_lt_zero.mpr y) hb)]
  refine ⟨_,u.ordinary p,?_⟩
  intro w h
  simp only [f,max_eq_left (neg_le_neg h),sampleAt,
    dite_eq_left (And.intro (neg_pos.mpr hb) (neg_pos.mpr w.ha)),neg_neg,pin]

theorem lower_frozen (a : Bool) (hb : b<0) :
    Frozen (fun w => localEdge w p hj q y a v w.a) hb 0 := by
  have k := Orders.past_trace (p:=p) hj q a v
  have z := (initial p hj q y hv a hb).add (k.scale (if y then srcCoef p q y/2 else 0))
  simp only [mul_zero,add_zero] at z
  refine ⟨_,z,?_⟩
  intro w _
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true,SK.endpoint,Dyson.leg,zero_mul,pin]
end MWZ.BDOrderA.Native
