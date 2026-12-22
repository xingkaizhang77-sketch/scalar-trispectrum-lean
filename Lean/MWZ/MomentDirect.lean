module
public import MWZ.MomentDecay
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

open MWZ.Late Asymptotics
lemma remStrip (l v : ℝ) (N : ℂ) {F : Wave} (q : quad (fun t => F t - N)) :
    stripBound (fun b t => Trace.rem l v N F (t,b)) := by
  obtain ⟨C,hC,u⟩ := q.exists_pos
  obtain ⟨r,hr,j⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp u.bound
  apply strip_of_half (C:=2*C) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht b hb e
  have g : IntervalIntegrable (fun x : ℝ => C * (-x)^(-(1/2:ℝ))) MeasureTheory.volume t b := by
    have k := (intervalIntegral.intervalIntegrable_rpow' (a := -b) (b := -t)
      (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
    simpa only [zero_sub,neg_neg] using k.symm.const_mul C
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le e _ g)
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg
        (fun z => z^(-(1/2:ℝ))),integral_rpow (Or.inl (by norm_num)),
        show -(1/2:ℝ)+1 = 1/2 by norm_num]
    nlinarith [mul_nonneg hC.le (Real.rpow_nonneg (neg_pos.mpr hb).le ((1:ℝ)/2))]
  apply Filter.Eventually.of_forall
  intro x hx
  have a := hx.2.trans_lt hb
  have b' := neg_pos.mpr a
  have z : ‖F x - N‖ ≤ C * ‖x^2‖ := j (show x ∈ Ioo r 0 from ⟨ht.1.trans hx.1,a⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)] at z
  simp only [InIn.density,Bulk.power,norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg a,norm_cpow_eq_rpow_re_of_pos b']
  rw [show (Δ v).re = 3/2 by simp [Δ,ix], show (ix l).re = 0 by simp [ix],Real.rpow_zero,one_mul]
  calc
    _ ≤ (-x)^((3:ℝ)/2) * (C*x^2) / (-x)^4 := by gcongr
    _ = _ := by
      rw [show -(1/2:ℝ) = (3:ℝ)/2 - ↑(2:ℕ) by norm_num,Real.rpow_sub_natCast b'.ne']
      field_simp

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q a : Bool) (v : ℝ)
lemma contact (l : Vec) : stripBound (fun b t => Trace.contactRem p l q a v (t,b)) := by
  let U := Trace.leg (mag l) a
  apply remStrip
  rw [sq]
  exact (U.prod U).jet

lemma grad (k l : Vec) : stripBound (fun b t => Trace.gradRem p k l q a v (t,b)) := by
  apply remStrip
  let U := Dyson.leg (mag l) a
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simp
  have kv : quad (vel U.v) := by simpa only [Trace.speed,U,sub_zero] using (Trace.speed (mag l) a).jet
  have f : bounded U.f := (Trace.leg (mag l) a).bd
  have g : bounded (vel U.v) := (Trace.speed (mag l) a).bd
  apply ((kv.times g).add ((h.times (bmul f f)).const_mul_left (scalar k l))).neg_left.congr_left
  intro t
  simp only [Bulk.cross,InIn.contraction,vel,U]
  ring

include hl eq in
lemma direct (hv : v≠0) : decay (Tie.residue3 p q a v k l) := by
  apply decay_of_strip (Tie.residue_small p hl eq q a v hv)
  obtain ⟨C,hC,u⟩ := contact p q a v l
  obtain ⟨D,hD,g⟩ := grad p q a v k l
  refine ⟨‖MWZ.sign a‖ * (‖plainCoef p‖ * C + ‖gradCoef p q‖ * D),by positivity,?_⟩
  filter_upwards [u,g] with t ht ht' b hb e
  rw [Tie.residue_eq p hl eq q a v hb e,norm_mul,norm_mul,norm_I,one_mul,
    mul_assoc _ (_+_),add_mul,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ht b hb e) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (ht' b hb e) (norm_nonneg _))

end MWZ.Moment

