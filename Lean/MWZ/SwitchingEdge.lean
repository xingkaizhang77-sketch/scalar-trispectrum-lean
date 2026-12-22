module
public import MWZ.SwitchingEnd
public import MWZ.FieldIdentity
/-! Real-edge identification with the actual finite mixed propagators used by FieldIdentity, including their velocity at both endpoints. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

open MWZ.Window.Split
variable (p : Model) (a : Bool) (hj : 0<mag j)
include hj in
lemma child_real (b y : Bool) (ht : t ∈ Icc w.a w.b) :
    child (straight w) p j 0 a b y (LogPlane.edge t) = Split.inner w p j false y a b t := by
  change child (straight w) p j 0 a b y ((straight w).z a t) = _
  rw [child,← leaf_eval _ _ _ _ _ (LogPlane.mix p b 0 false j y).diff ht,leaf,Split.inner]
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal w).support] with x hx
  have h : x<0 := (Dyson.conformal w).negative x hx
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  rw [← mul_assoc,show (straight w).jac b x * _ = _ from mix_real w p b 0 false hj h y,
    real_bond _ _ hj hm (ht.2.trans_lt w.hb) h]
  simp only [LogPlane.switch,zero_mul,neg_zero,Real.exp_zero,ofReal_one,one_mul]
  rfl

include hj in
theorem wave_real (ht : t ∈ Icc w.a w.b) :
    wave (straight w) p j 0 a (LogPlane.edge t) =
      (hard w p hj false false a).f t + (hard w p hj false true a).f t := by
  simp only [wave,child_real p a hj _ _ ht,contracted w p hj _ _ _ ht]

include hj in
theorem velocity_real (le : w.a<w.b) (ht : t ∈ Icc w.a w.b) :
    deriv (wave (straight w) p j 0 a) (LogPlane.edge t) =
      t*((hard w p hj false false a).v t + (hard w p hj false true a).v t) := by
  have n := ht.2.trans_lt w.hb
  have u := (((hard w p hj false false a).first t n).add
    ((hard w p hj false true a).first t n)).hasDerivWithinAt (s:=Icc w.a w.b)
  have q := (((wave_diff (straight w) p j 0 a (LogPlane.edge t)).hasDerivAt).scomp t
    (edge_der n)).hasDerivWithinAt (s:=Icc w.a w.b)
  have m := u.congr (f₁:=wave (straight w) p j 0 a ∘ LogPlane.edge)
    (fun _ hx => wave_real p a hj hx) (wave_real p a hj ht)
  have f := uniqueDiffOn_Icc le t ht
  have r := (q.derivWithin f).symm.trans (m.derivWithin f)
  rw [smul_eq_mul] at r
  rw [← r, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr n.ne)]

lemma power_real (u : ℂ) (ht : t<0) :
    exp (u*LogPlane.edge t) = Bulk.power u t := by
  rw [LogPlane.edge,ofReal_log (neg_pos.mpr ht).le,Bulk.power,cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),mul_comm]

lemma factor_real (v e : ℝ) (ht : t<0) :
    factor e v (LogPlane.edge t) = exp (e*(t:ℂ)) * (Bulk.power (Δ v) t/(t:ℂ)^3) := by
  have h : exp (LogPlane.edge t) = -(t:ℂ) := neg_eq_iff_eq_neg.mp (edge_eta ht)
  rw [factor,edge_eta ht,sub_mul,exp_sub,power_real _ ht,
    show (3:ℂ)*LogPlane.edge t=(3:ℕ) • LogPlane.edge t by simp,exp_nsmul,h]
  ring

include hj in
lemma K_real (ht : t<0) :
    LogPlane.lamp a j false (LogPlane.edge t) = (Dyson.leg (mag j) a).f t ∧
    LogPlane.lamp a j true (LogPlane.edge t) = (Dyson.leg (mag j) a).v t := by
  rw [light_edge _ _ _ hj ht,light_edge _ _ _ hj ht]
  exact ⟨Dyson.external_eq (fun _ => mag j) (i:=0) hj a t,Dyson.slope_eq (fun _ => mag j) (i:=0) hj a ht⟩

include hj in
theorem surface_real (v e : ℝ) (le : w.a<w.b) (ht : t∈Icc w.a w.b) :
    surface p a v j (straight w) e 0 t = exp (e*(t:ℂ)) * Fields.surface p hj w a v t := by
  have n := ht.2.trans_lt w.hb
  change boundary p a v e j (wave (straight w) p j 0 a) (LogPlane.edge t) = _
  rw [boundary,factor_real _ _ n,wave_real p a hj ht,velocity_real p a hj le ht,
    (K_real a hj n).1,power_real _ n,mul_assoc]
  rfl
end MWZ.Switching
