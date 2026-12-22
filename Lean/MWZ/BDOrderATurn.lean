module
public import MWZ.BDOrderAFreeze
import all MWZ.CutTurn
import all Clock.CommonLate

/-! Both ordinary past limits and switched past limits of the common
closing discrepancy. The closing time is held fixed throughout. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Moving MWZ.Window MWZ.Window.Split MWZ.Orders
set_option maxHeartbeats 650000
variable {F : Cutoffs → ℂ} {b : ℝ} {c d : ℂ}

theorem fixedOrdinary (hb : b<0) (g : Stable F c)
    (l : Tendsto (fun T => Tilt.sampled F (T,b)) atBot (𝓝 d)) : At F b d := by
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
  apply fixedMean hb (u.ordinary p)
  intro w _ h
  simp only [f,max_eq_left (neg_le_neg h),sampleAt,
    dite_eq_left (And.intro (neg_pos.mpr hb) (neg_pos.mpr w.ha)),neg_neg,pin]

lemma turnPrimitive {r m : ℝ} {u du V F : Wave} (hu : Free r (Δ m) u du)
    (h : CommonLate.Source F) {A : ℂ}
    (a : Tendsto (fun T : ℝ => ∫ x in -T..-1, density u F x) atTop (𝓝 A)) (hb : b<0) :
    ∃ z, Tendsto (fun T : ℝ => Bulk.turn T V u F b) atBot (𝓝 z) := by
  have i {x y : ℝ} (hx : x<0) (hy : y<0) :=
    ((density_cont hu h.reg).mono (negInterval hx hy)).intervalIntegrable (μ:=volume)
  refine ⟨_,(((a.comp tendsto_neg_atBot_atTop).add_const
    (∫ x in (-1:ℝ)..b, density u F x)).const_mul (V b)).congr' ?_⟩
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T ht
  simp only [Function.comp_apply,neg_neg,Bulk.turn]
  rw [intervalIntegral.integral_add_adjacent_intervals (i ht neg_one_lt_zero)
    (i neg_one_lt_zero hb)]

variable (p : Model) {j : Vec} (hj : 0<mag j) (q y a : Bool) {v : ℝ} (hv : v^2=p.m^2)
include hv hj
theorem upperOrdinary (hb : b<0) :
    ∃ z, Tendsto (fun T => Tilt.sampled (turn p hj q y a v) (T,b)) atBot (𝓝 z) := by
  cases a
  · exact ⟨0,by simp [Tilt.sampled,turn]⟩
  let V := asVacuum (vacuumAt p hj) hv
  obtain ⟨_,l⟩ := source_start p q y true V.negative V.negData
  obtain ⟨_,k⟩ := source_start p q y false V.free V.posData
  have g := source_ok p (mag j) q y true
  have h := source_ok p (mag j) q y false
  obtain ⟨_,s⟩ := turnPrimitive (V:=V.u) V.negative g l hb
  obtain ⟨_,t⟩ := turnPrimitive (V:=V.v) V.free h k hb
  obtain ⟨_,u⟩ := turnPrimitive (V:=Bulk.logDeriv V.du) V.negative g l hb
  obtain ⟨_,z⟩ := turnPrimitive (V:=Bulk.logDeriv V.dv) V.free h k hb
  have w := ((s.sub t).mul_const (CommonLate.gain (mag j) v b)).sub
    ((u.sub z).mul_const (CommonLate.loss (mag j) v b))
  let C (a : Bool) := if y then srcCoef p q y / 2 *
    ((-1/(b:ℂ))^3 * Bulk.power (Δ v) b * Bulk.power (ix (Split.freq p q)) b *
      ((Dyson.leg (mag j) a).f * (Dyson.leg (mag j) a).f) b) else 0
  refine ⟨_,(w.add_const (C true - C false)).congr' ?_⟩
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  let W : Cutoffs := ⟨T,b,hT,hb⟩
  have o := at_turn p hj q y hv W
  rw [CommonLate.edge_eq] at o
  rw [Tilt.sampled,dite_eq_left (And.intro hT hb)]
  change _ = localEdge W p hj q y true v W.b - localEdge W p hj q y false v W.b
  rw [localEdge, localEdge]
  change _ = boundary W p hj q y true v W.b + C true - (boundary W p hj q y false v W.b + C false)
  rw [add_sub_add_comm,o]
  rfl

theorem turn_limit :
    Tendsto (turned p hj q y a v) future (𝓝 0) ∧
    ∀ b, b<0 → Tendsto (fun T => Tilt.sampled (turn p hj q y a v) (T,b)) atBot
      (𝓝 (turned p hj q y a v b)) ∧ At (turn p hj q y a v) b (turned p hj q y a v b) := by
  have i : Stable (turn p hj q y a v) 0 := by
    cases a
    · simpa [show turn p hj q y false v = fun _ => 0 from funext fun _ => sub_self _] using (Stable.future (B:=fun _ => 0) (y:=0) tendsto_const_nhds)
    exact paired p hj q hv y
  have u (b : ℝ) (hb : b<0) :
      Tendsto (fun T => Tilt.sampled (turn p hj q y a v) (T,b)) atBot
        (𝓝 (turned p hj q y a v b)) := by
    obtain ⟨_,s⟩ := upperOrdinary p hj q y a hv hb
    rw [turned,s.limUnder_eq]
    exact s
  have h := fun b hb => fixedOrdinary hb i (u b hb)
  refine ⟨?_,fun b hb => ⟨u b hb,h b hb⟩⟩
  obtain ⟨L,t,d⟩ := i.result.switchBeforeLate
  apply t.congr'
  filter_upwards [d,negTop] with b j k using BDOrderBC.unique j (h b k)
end MWZ.BDOrderA.Native
