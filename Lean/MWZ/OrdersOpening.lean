module
public import MWZ.OrdersPast
import all Clock.ContactSurface
import all Clock.CommonLate
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Moving MWZ.Window MWZ.Window.Split
lemma three_half {t : ℝ} (ht : 0<t) : Real.sqrt (t^3) = t^((3:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul ht.le]; norm_num
lemma root {f : Wave} (c : ContinuousOn f (Ioi 0)) {K : ℝ}
    (u : ∀ t : ℝ, t ∈ Ioc (0:ℝ) 1 → Real.sqrt (t^3) * ‖f t‖ ≤ K) :
    AtZero f := by
  have i := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : -1 < -(1/2:ℝ))
  refine ⟨c,?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp i).const_mul K).mono'
    ((((continuous_ofReal.continuousOn.mul c).mono Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have v := ht.1
  rw [Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos v]
  apply le_trans _ (mul_le_mul_of_nonneg_right (u t ht) (Real.rpow_nonneg v.le _))
  rw [mul_right_comm, three_half v,← Real.rpow_add v]
  norm_num

variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool) {v : ℝ}
    (hv : v^2 = p.m^2)
include hj in
private lemma past_trace (a : Bool) (v : ℝ) :
    let U := Dyson.leg (mag j) a
    Stable (fun w => SK.endpoint (Split.freq p q) v (U.f*U.f) w.a) 0 := by
  let r := mag j
  let g := (Dyson.leg r a).f*(Dyson.leg r a).f
  let f := fun t : ℝ => SK.endpoint (Split.freq p q) v g (-t)
  have h := light_data r (Dyson.branchSign a) (Dyson.branch_sq a)
  have k := past_zero (Split.freq p q) v (add_pos hj hj) (Dyson.branch_sq a) (h.prod h).field
  have z : Continuous g := by
    simp only [g,Dyson.leg,Bulk.external,light,plane,Pi.mul_def]; fun_prop
  have c : ContinuousOn f (Ioi 0) := by
    have t (w : ℂ) : ContinuousOn (fun x => power w (-x)) (Ioi 0) :=
      (show Bulk.Reg (power w) from fun _ hx => (power_deriv _ _ hx).continuousAt.continuousWithinAt).comp
        continuous_neg.continuousOn (fun _ hx => neg_lt_zero.mpr hx)
    exact ((((continuousOn_const.div (continuous_ofReal.comp continuous_neg).continuousOn
      (fun _ hx => ofReal_ne_zero.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx)).ne)).pow 3).mul
      (t _)).mul (t _)).mul (z.comp continuous_neg).continuousOn
  have k' : Reads (fun w => f (-w.a)) 0 := by simpa only [f,g,neg_neg,Dyson.leg] using k
  suffices m : AtZero f by
    simpa only [f,neg_neg] using m.stable k'
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((z.comp continuous_neg).continuousOn (s:=Icc 0 1))
  apply root c (K:=K)
  intro t ht
  have u := ht.1
  apply le_trans _ (b t ⟨u.le,ht.2⟩)
  simp only [f,SK.endpoint,norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,
    Real.norm_eq_abs,abs_of_pos u,
    Bulk.power,norm_cpow_eq_rpow_re_of_pos u,neg_neg]
  norm_num [Δ,ix]
  rw [←three_half u]
  have w := Real.sq_sqrt (by positivity : 0≤t^3)
  exact le_of_eq (by field_simp;linear_combination ‖g (-t)‖*w)

include hv
theorem past_branch (a : Bool) :
    Stable (fun w => boundary w p hj q y a v w.a) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := ne p hv
  cases a
  · have u := (moving p q y V.free V.posData V.negative V.negData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.congr
    intro w _
    obtain ⟨_,_,a,b⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) 1 (by norm_num) V.u V.du
      (Split.hard w p hj q y false).f (Split.hard w p hj q y false).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_one] at z
    change flux _ _ (external (mag j) 1 (by norm_num)).f (external (mag j) 1 (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) 1 (by norm_num)) = light (mag j) 1 (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc]
  · have u := (moving p q y V.negative V.negData V.free V.posData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.congr
    intro w _
    obtain ⟨a,b,_,_⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) (-1) (by norm_num) V.v V.dv
      (Split.hard w p hj q y true).f (Split.hard w p hj q y true).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_neg,ofReal_one] at z
    change flux _ _ (external (mag j) (-1) (by norm_num)).f (external (mag j) (-1) (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) (-1) (by norm_num)) = light (mag j) (-1) (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc]

theorem past_edge (a : Bool) :
    Stable (fun w => localEdge w p hj q y a v w.a) 0 := by
  have k := past_trace (p:=p) hj q a v
  have z := (past_branch p hj q y hv a).add
    (k.scale (if y then srcCoef p q y/2 else 0))
  simp only [mul_zero,add_zero] at z
  apply z.congr
  intro w _
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true,SK.endpoint,
    Dyson.leg,zero_mul]


end MWZ.Orders
