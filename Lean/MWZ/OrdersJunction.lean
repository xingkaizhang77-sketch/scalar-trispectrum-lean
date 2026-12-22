module
public import MWZ.OrdersOrdinary
import all MWZ.CutTurn
import all Clock.CommonLate
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Moving MWZ.Window MWZ.Window.Split

variable {r m : ℝ} {u du F : Wave}
lemma source_start (p : Model) (q y a : Bool)
    (hu : Free r (Δ m) u du) (bd : BDData r (if a then -1 else 1) u du) :
    ∃ A, Tendsto (fun T : ℝ => ∫ x in -T..-1,
      density u (Split.source p r q y a) x) atTop (𝓝 A) := by
  let l := Split.freq p q
  let U := Dyson.leg r a
  let B := Bulk.power (ix l)*U.f
  let s : ℝ := if a then -1 else 1
  have inc : Incoming r s U.f U.v := by
    have t := light_incoming r s (extNorm r) (show (s:ℂ)^2=1 by cases a <;> simp [s])
    cases a <;> simpa [s,U,Dyson.branchSign,Dyson.leg,Bulk.external] using t
  have c : Bulk.Reg B := (show Bulk.Reg (Bulk.power (ix l)) from
    fun t h => (power_deriv _ _ h).continuousAt.continuousWithinAt).mul U.cf
  have j : pastBound (fun x => B x/x) := by
    have z : pastBound (Bulk.power (ix l)) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
      simp [CommonLate.phase_one l t ht]
    simpa only [B,Pi.mul_apply,mul_div_assoc,one_mul] using z.mul inc.1
  have z := SoftRetarded.incoming_integral neg_one_lt_zero hu bd.incoming.1 c j
  have e := early_zero (U:=U) l inc bd.incoming
  let H := earlyBracket l U u du
  refine ⟨_,(((z.const_mul (Moving.D p q y m * -I)).add
      ((e.const_sub (H (-1))).const_mul (Moving.W p q y))).comp tendsto_neg_atTop_atBot).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  have i := neg_lt_zero.mpr ht
  have ii (f : Wave) (hf : Bulk.Reg f) :=
    ((density_cont hu hf).mono (negInterval i neg_one_lt_zero)).intervalIntegrable (μ:=volume)
  have a1 := bracket_diff (pushed m l U) hu _ _ i neg_one_lt_zero
  simp only [Function.comp_apply,H,←show (∫ x in -T..-1, density u (push m l U) x) =
      earlyBracket l U u du (-1) - earlyBracket l U u du (-T) by exact a1,
    ←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_add ((ii B c).const_mul _) ((ii _ (pushed m l U).cf).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  cases y <;> cases q <;>
    simp only [density,Moving.D,Moving.W,push,B,U,l,Split.source,srcCoef,Split.freq,
      Window.charge,ix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      Bool.false_eq_true,ite_true,ite_false,map_mul,map_div₀,map_sub,map_one,ofReal_neg,
      map_neg,map_ofNat,conj_I,conj_ofReal,starRingEnd_self_apply] <;> ring_nf <;>
      simp only [I_sq,show I^3=-I from by rw [pow_succ,I_sq,neg_one_mul]] <;> ring

lemma primitive (hu : Free r (Δ m) u du) (hm : m≠0)
    (h : CommonLate.Source F) :
    AtZero (fun T : ℝ => ∫ x in -T..-1, density u F x) := by
  have g := density_cont hu h.reg
  have c : ContinuousOn (fun T : ℝ => ∫ x in -T..-1, density u F x) (Ioi 0) := by
    intro T ht
    have t := neg_lt_zero.mpr (mem_Ioi.mp ht)
    exact ((intervalIntegral.integral_hasDerivAt_left
      (g.mono (negInterval t neg_one_lt_zero)).intervalIntegrable
      (g.stronglyMeasurableAtFilter isOpen_Iio (-T) t)
      (g.continuousAt (Iio_mem_nhds t))).scomp T
      (hasDerivAt_id' T).neg).continuousAt.continuousWithinAt
  let w : Wave := fun x => ↑(Real.sqrt ((-x)^3))
  have hw : Controlled (-1) w :=
    ⟨1,one_pos.le,fun x _ _ => by simp [w,abs_of_nonneg (Real.sqrt_nonneg _)]⟩
  obtain ⟨K,_,b⟩ := turn_bound hw (free_control hu hm (-1)).1 h.late
  apply root c (K:=K)
  intro t ht
  have k := b (-t) (neg_le_neg ht.2) (neg_lt_zero.mpr ht.1)
  simp only [turn,w,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    neg_neg] at k
  rw [intervalIntegral.integral_symm,norm_neg]
  exact k

lemma moving_turn {g V : Wave} (hu : Free r (Δ m) u du) (hm : m≠0)
    (h : CommonLate.Source F) (hv : Controlled (-1) V)
    (l : Tendsto g future (𝓝 0)) {A : ℂ}
    (a : Tendsto (fun T : ℝ => ∫ x in -T..-1, density u F x) atTop (𝓝 A)) :
    Stable (fun w => turn w.a V u F w.b*g w.b) 0 := by
  obtain ⟨K,_,b⟩ := turn_bound hv (free_control hu hm (-1)).1 h.late
  have d : Tendsto (fun t => turn (-1) V u F t*g t) future (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := l.norm.const_mul K
    rw [norm_zero,mul_zero] at z
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with t ht
    rw [norm_mul];exact mul_le_mul_of_nonneg_right (b t ht.1.le ht.2) (norm_nonneg _)
  have j : Tendsto (fun t => V t * g t) future (𝓝 0) := by
    obtain ⟨C,c,w⟩ := hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := l.norm.const_mul C
    rw [norm_zero,mul_zero] at z
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with t ht
    have k := (w t ht.1.le ht.2).trans (mul_le_of_le_one_right c
      (Real.sqrt_le_one.mpr (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))))
    rw [norm_mul];exact mul_le_mul_of_nonneg_right k (norm_nonneg _)
  have m := (((primitive hu hm h).ordinary a).mul j).add (Stable.future d)
  rw [zero_mul,add_zero] at m
  apply m.congr
  intro w _
  have i {x y : ℝ} (hx : x<0) (hy : y<0) :=
    ((density_cont hu h.reg).mono (negInterval hx hy)).intervalIntegrable (μ:=volume)
  simp only [turn,neg_neg]
  rw [←intervalIntegral.integral_add_adjacent_intervals (i w.ha neg_one_lt_zero) (i neg_one_lt_zero w.hb)]
  ring
end MWZ.Orders
