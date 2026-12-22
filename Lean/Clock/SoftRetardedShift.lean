module
public import Clock.SoftRetardedPair
/-! Apply the heavy equation to the phase times the full external leg.
Keeping the Green bracket gives exactly the shift s ↦ s + 2 in the
Mellin representation, before evaluating the integral. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD
variable {k m : ℝ} (H : Vacuum k m) (l : ℝ)

def incomingLeg (k : ℝ) := external k 1 (by norm_num)
def shiftWindow (l m : ℝ) := (Cutoffs.mk (-1) (-1) (by norm_num) (by norm_num)).window (-l) m

def shiftedSource (k l m : ℝ) : Wave :=
  (I*χ 1 l m*(2*ix (-l))) • ((shiftWindow l m).P*vel (incomingLeg k).v)

lemma shifted_reg : Reg (shiftedSource k l m) :=
  ((shiftWindow l m).cp.mul (cvel (incomingLeg k).cv)).const_smul _

def forced (k l m : ℝ) : Sol k (Δ m) (Fminus (k := k) l - shiftedSource k l m) where
  f := (I*χ 1 l m) • ((shiftWindow l m).P*(incomingLeg k).f)
  v := (I*χ 1 l m) • rate (shiftWindow l m) (incomingLeg k)
  first x hx := ((phase_source (shiftWindow l m) (incomingLeg k) x hx).1).const_mul _
  second x hx := by
    apply ((phase_source (shiftWindow l m) (incomingLeg k) x hx).2).const_mul (I*χ 1 l m) |>.congr_deriv
    have e := coeff_id (m := m) l
    have hn := ofReal_ne_zero.mpr hx.ne
    simp only [Fminus,bareSource,source,zero_mul,add_zero,incomingLeg,shiftWindow,Cutoffs.window,shiftedSource,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply]
    rw [show (external k 1 (by norm_num)).k = (k:ℂ) from rfl]
    field_simp
    linear_combination power (ix (-l)) x*(external k 1 (by norm_num)).f x * e
  cf := (rgM l).sub (shifted_reg l)

theorem shift_finite (a b : ℝ) (ha : a < 0) (hb : b < 0) :
    (∫ x in a..b, density H.u (Fminus (k := k) l) x) -
    (∫ x in a..b, density H.u (shiftedSource k l m) x) =
    bracket (forced k l m) H.u H.du b - bracket (forced k l m) H.u H.du a := by
  rw [← bracket_diff (forced k l m) H.free a b ha hb,
    ← intervalIntegral.integral_sub
      (((density_cont H.free (rgM (k := k) l)).mono (negInterval ha hb)).intervalIntegrable)
      (((density_cont H.free (shifted_reg (k := k) (m := m) l)).mono
        (negInterval ha hb)).intervalIntegrable)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [density,Pi.sub_apply]
  ring

lemma shift_past : Tendsto (bracket (forced k l m) H.u H.du) atBot (𝓝 0) := by
  have e := (early_zero (-l) (light_incoming k 1 (extNorm k) (by norm_num))
    H.posData.incoming).const_mul (I*χ 1 l m)
  rw [mul_zero] at e
  apply e.congr'
  refine .of_forall fun t => ?_
  simp only [bracket,forced,shiftWindow,incomingLeg,external,Cutoffs.window,Pi.smul_apply,smul_eq_mul,
    rate,earlyBracket,Pi.mul_apply,ofReal_one]
  ring

private lemma small_flux {u r : Wave} (h : Controlled (-1) u) (hr : quad r) :
    Tendsto (fun x : ℝ => u x*r x/(x:ℂ)^3) future (𝓝 0) := by
  obtain ⟨A,hA,w⟩ := h
  have b : bounded (fun t => -u t/power (3/2) t) := by
    apply IsBigO.of_bound A
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with t ht
    have hp := neg_pos.mpr ht.2
    rw [norm_div,norm_neg,norm_one,mul_one,power,norm_cpow_eq_rpow_re_of_pos hp,
      show ((3/2:ℂ)).re = 3/2 by norm_num,
      div_le_iff₀ (Real.rpow_pos_of_pos hp _),
      show (3:ℝ)/2 = ↑(3:ℕ)*((1:ℝ)/2) by norm_num,Real.rpow_natCast_mul hp.le,← Real.sqrt_eq_rpow]
    exact w t ht.1.le ht.2
  apply ((vanishing hr).zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp b)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := neg_pos.mpr (mem_Iio.mp ht)
  have e : power (3/2) t * power (3/2) t = -(t:ℂ)^3 := by
    unfold power
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hp.ne'),show (3/2:ℂ)+3/2=↑(3:ℕ) by norm_num,
      cpow_natCast,ofReal_neg]
    ring
  rw [div_mul_div_comm,e]
  ring

lemma shift_future (hm : m ≠ 0) :
    Tendsto (fun x => bracket (forced k l m) H.u H.du x -
      bracket (vacuumPart (k := k) (m := m) l) H.u H.du x) future (𝓝 0) := by
  obtain ⟨h,g⟩ := free_control H.free hm (-1)
  have j := light_jet k 1 (extNorm k) (by norm_num)
  have a := (phase_bounded (-l)).times ((j.value.const_mul_left (ix (-l))).add j.slope)
  have b := (phase_bounded (-l)).times j.value
  have w := ((small_flux h a).sub (small_flux g b)).const_mul (I*χ 1 l m)
  rw [sub_zero,mul_zero] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp ht).ne
  simp only [bracket,forced,incomingLeg,external,shiftWindow,Cutoffs.window,rate,logDeriv,
    Pi.smul_apply,smul_eq_mul,Pi.mul_apply,vacuumPart,particular,localTerm,
    show weight (-l) m I (extNorm k) = I*χ 1 l m*extNorm k by
      simp only [weight,χ,ofReal_one,neg_neg,ofReal_neg,neg_sq];ring]
  field_simp
  ring

theorem shift_limit (hm : m ≠ 0) {ι : Type} {f : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a f atBot) (hb : Tendsto b f future) :
    Tendsto (fun i => -I*(∫ x in a i..b i, density H.u (shiftedSource k l m) x))
      f (𝓝 (incomingMoment H l)) := by
  have h : (-1:ℝ) < 0 := by norm_num
  have p : pastBound (fun t : ℝ => Fminus (k := k) l t / t) := by
    simpa only [ofReal_one] using early l k 1 (by norm_num)
  have r := (incoming_integral h H.free H.posData.incoming.1 (rgM l) p).comp ha
  have t := (coeff_limit (vacuumPart l) hm H.free (rgM l) (qM l) h).comp hb
  have w := (((r.add t).sub ((shift_future H l hm).comp hb)).add
    ((shift_past H l).comp ha)).const_mul (-I)
  rw [sub_zero,add_zero] at w
  apply w.congr'
  filter_upwards [ha.eventually (eventually_lt_atBot 0),hb.eventually self_mem_nhdsWithin]
    with i ia ib
  have j := density_cont H.free (rgM (k := k) l)
  simp only [Function.comp_apply]
  rw [← add_sub_assoc,intervalIntegral.integral_add_adjacent_intervals
    ((j.mono (negInterval ia h)).intervalIntegrable)
    ((j.mono (negInterval h ib)).intervalIntegrable)]
  linear_combination -I * shift_finite H l (a i) (b i) ia ib

end Clock.Bulk.SoftRetarded
