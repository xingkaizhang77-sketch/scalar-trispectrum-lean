module
public import MWZ.PulsePacket
/-! Damping at the initial surface only. The two factors may have
different damping rates. This is not a deformation of a bulk contour. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Fields
variable (p : Model) {i j : Vec} (hj : 0<mag j) {z : ℝ} (hz : z^2=p.m^2)

def switchOn (e t : ℝ) := (Real.exp (e*t):ℂ)

lemma switch_pair (a b t : ℝ) :
    switchOn a t * switchOn b t = switchOn (a+b) t := by
  simp only [switchOn,← ofReal_mul,← Real.exp_add,add_mul]

lemma off {e : ℝ} (he : 0 < e) (l : ℝ)
    (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (bv : BDData k (-s) v dv) (hm : m≠0) :
    Reads (fun w => switchOn e w.a * (pulse m k s u (-w.a) * pairEdge l k v dv w.a)) 0 := by
  have c := safe_pair l hu bu hv hm
  have y : Mean.Safe (fun x => switchOn e x * (pulse m k s u (-x) * pairEdge l k v dv x)) := by
    have d : Continuous (switchOn e) := by unfold switchOn; fun_prop
    have h := ((d.tendsto 0).mono_left (nhdsWithin_le_nhds (s:= Iio 0))).isBigO_one ℝ
    exact ⟨d.continuousOn.mul c.cont,by simpa only [one_mul] using h.mul c.near⟩
  apply y.read
  obtain ⟨K,hK,B⟩ := Fields.pulse_bound hu bu hm
  obtain ⟨L,hL,A⟩ := edge_bounded l hv bv hm
  have t := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 e he).add
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) e he)).const_mul (K*L)
  simp only [Real.rpow_zero,Real.rpow_natCast,zero_add,mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (t.comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [norm_mul,switchOn,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_mul]
  have h := B (-x) (neg_pos.mpr hx)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h (A x hx.le) (norm_nonneg _) ((norm_nonneg _).trans h))
    (Real.exp_pos _).le).trans_eq ?_
  simp only [Initial.growth,Function.comp_apply,neg_mul_neg]
  ring

lemma off_front {e : ℝ} (he : 0<e)
    (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (bv : BDData k (-s) v dv) (hm : m≠0) :
    Join.First (fun w => switchOn e w.a * front p false true m k s u v dv w) 0 := by
  let l := Split.freq p false
  have d := (off he l hu bu hv bv hm).scale (-Moving.W p false true)
  rw [mul_zero] at d
  refine Join.make (f:=fun x => -Moving.W p false true *
    (switchOn e x * (pulse m k s u (-x) * pairEdge l k v dv x))) ?_ d
  intro a ha
  have h := ((((end_edge l hv hm).sub_const (pairEdge l k v dv a)).const_mul
      (Moving.W p false true)).const_mul (pulse m k s u (-a))).const_mul (switchOn e a)
  rw [show -Moving.W p false true * (switchOn e a * (pulse m k s u (-a) * pairEdge l k v dv a))
    = switchOn e a * (pulse m k s u (-a) * (Moving.W p false true * (0-pairEdge l k v dv a))) by ring]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Join.closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩),front,l,restrictTo]

theorem off_initial {a d : ℝ} (h : 0<a+d) (b : Bool) :
    Join.First (fun w => switchOn a w.a * switchOn d w.a * Fields.initial p hj hz b w) 0 := by
  let V := asVacuum (vacuumAt p hj) hz
  have n := Moving.ne p hz
  let g := 2*I*p.Λ * (-(mag j:ℂ)^2 * extNorm (mag j))
  have z0 : Moving.W p false false = 0 := rfl
  cases b
  · have c := (off_front p h V.free V.posData V.negative V.negData n).scale g
    rw [mul_zero] at c
    apply c.change
    intro w _
    simp only [switch_pair,Fields.initial,remnant,front,V,g,z0,Bool.false_eq_true,ite_false]
    ring
  · have c := (off_front p h V.negative V.negData V.free (by simpa using V.posData) n).scale g
    rw [mul_zero] at c
    apply c.change
    intro w _
    simp only [switch_pair,Fields.initial,remnant,front,V,g,z0,ite_true]
    ring

end MWZ.Pulse
