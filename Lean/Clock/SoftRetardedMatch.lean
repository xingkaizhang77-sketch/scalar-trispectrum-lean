module
public import Clock.SoftRetardedContour
public import Clock.SoftRetardedShift
public import Clock.BDModeUnique

/-! The Green finite part agrees with analytic continuation. Rotate only
the shifted, convergent moment, then restore the momentum and phase
normalizations of the external leg. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD BD.Schlafli
variable {k m : ℝ} (H : Vacuum k m) (l : ℝ)

private lemma phase_convert {t : ℝ} (ht : t < 0) (hk : 0 < k) :
    power (3/2) t * power (ix (-l)) t/t/k =
      -(k:ℂ)^(BD.a (-l))*(↑(-k*t:ℝ):ℂ)^(BD.a l+2) := by
  have hn := ofReal_ne_zero.mpr hk.ne'
  have tn := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  rw [power,power,show -k*t=k*(-t) by ring,ofReal_mul,
    mul_cpow_ofReal_nonneg hk.le (neg_pos.mpr ht).le,
    ← cpow_add _ _ tn,show 3/2+ix (-l)=BD.a l+2+1 by unfold BD.a ix;push_cast;ring,
    cpow_add _ _ tn,cpow_one,← mul_assoc,neg_mul,← cpow_add _ _ hn,
    show BD.a (-l)+(BD.a l+2) = -1 by unfold BD.a ix;push_cast;ring,
    cpow_neg,cpow_one]
  rw [show (t:ℂ) = -↑(-t:ℝ) by simp]
  field_simp

private lemma phase_axis (m x : ℝ) :
    exp (Real.pi*l/2)/S*radialLog l m (x+↑(-(Real.pi/2))*I) =
    (↑(Real.exp x):ℂ)^(BD.a l+2) * exp (I*↑(Real.exp x))*outgoing m (Real.exp x) := by
  have e : exp ((x:ℂ)+↑(-(Real.pi/2))*I) = -I*↑(Real.exp x) := by
    rw [exp_add,ofReal_neg,ofReal_div,ofReal_ofNat,neg_mul,exp_neg,
      exp_pi_div_two_mul_I,inv_I,ofReal_exp,mul_comm]
  have p := Real.exp_pos x
  rw [radialLog,e,neg_mul,neg_neg,outgoing,Schlafli.edge,← mul_div_assoc (-I),Schlafli.factor,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr p.ne'),← ofReal_log p.le,Real.log_exp]
  have b : exp ((Real.pi:ℂ)*l/2) * exp ((BD.a l+2)*((x:ℂ)+↑(-(Real.pi/2))*I)) =
      exp ((x:ℂ)*(BD.a l+2))*exp (-I*Real.pi/4) := by
    rw [← exp_add,← exp_add]
    congr 1
    unfold BD.a ix
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [← neg_mul I (↑(Real.exp x):ℂ)]
  linear_combination S⁻¹ * exp (I*↑(Real.exp x)) * continuation m (-I*↑(Real.exp x)/2) * b

private def multiplier (k l m : ℝ) :=
  -(k:ℂ)^(BD.a (-l))*χ 1 l m*ix (-l)*(exp (Real.pi*l/2)/S)

private lemma multiplier_eq :
    multiplier k l m * BD.moment (BD.a l+2) m =
      (k:ℂ)^(BD.a (-l))*BD.ray l m 1 := by
  have e : BD.denom (BD.a l) m = (m:ℂ)^2+9/4-l^2+3*ix l := by
    unfold BD.denom BD.a ix
    ring_nf
    rw [I_sq]
    ring
  rw [BD.ray,BD.cont,e,multiplier,χ,ofReal_one,one_mul,
    show 2*BD.a l+3=2*ix (-l) by unfold BD.a ix;push_cast;ring]
  ring

private def time (k x : ℝ) := -(Real.exp x)/k
private lemma time_neg (hk : 0 < k) (x : ℝ) : time k x < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hk

private lemma point {t : ℝ} (hm : m ≠ 0) (ht : t < 0) :
    I*((t:ℂ)*density H.u (shiftedSource k l m) t) =
      (power (3/2) t * power (ix (-l)) t/t/k) * χ 1 l m * ix (-l) *
      exp (I*↑(-k*t:ℝ)) * outgoing m (-k*t) := by
  have tn := ofReal_ne_zero.mpr ht.ne
  have kn := ofReal_ne_zero.mpr H.pos.ne'
  rw [density,(mode_eq H.pos hm H.free H.field).1 ht]
  simp only [Schlafli.mode,shiftedSource,shiftWindow,Cutoffs.window,Pi.smul_apply,
    smul_eq_mul,Pi.mul_apply,vel,incomingLeg,external,light,plane,extNorm,
    mul_one,ofReal_mul,ofReal_neg,neg_mul,mul_neg]
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma bridge_point (hm : m ≠ 0) (x : ℝ) :
    I*(time k x • density H.u (shiftedSource k l m) (time k x)) =
    multiplier k l m * radialLog l m (x+↑(-(Real.pi/2))*I) := by
  have e := time_neg H.pos x
  have h : -k * time k x = Real.exp x := by
    unfold time
    field_simp [H.pos.ne']
  rw [real_smul,point H l hm e,phase_convert l e H.pos,h,multiplier,mul_assoc _ (exp _/S),
    phase_axis]
  ring

private theorem transformed (hm : m ≠ 0) (a b : ℝ) :
    -I*(∫ t in time k b..time k a, density H.u (shiftedSource k l m) t) =
    multiplier k l m * realTime l m a b := by
  have d (x : ℝ) (_ : x ∈ uIcc a b) : HasDerivAt (time k) (time k x) x :=
    (Real.hasDerivAt_exp x).neg.div_const k
  have c : ContinuousOn (time k) (uIcc a b) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have j : ContinuousOn (density H.u (shiftedSource k l m)) (time k '' uIcc a b) := by
    apply (density_cont H.free (shifted_reg l)).mono
    rintro _ ⟨x,_,rfl⟩
    exact time_neg H.pos x
  rw [intervalIntegral.integral_symm,neg_mul, mul_neg,neg_neg,
    ← intervalIntegral.integral_deriv_smul_comp' d c j,realTime,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => bridge_point H l hm x

/-- The finite part of the original oscillatory integral is the same
Mellin value used for the clock signal, for either sign of λ. -/
theorem moment_agreement (hm : m ≠ 0) : momentAgreement H l := by
  have a : Tendsto (time k) atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.atTop_mul_const
      (inv_pos.mpr H.pos))).congr'
    exact .of_forall fun t => by simp [time,div_eq_mul_inv]
  have b : Tendsto (fun x : ℝ => time k (-x)) atTop future := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [Function.comp_def,time] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).neg.div_const k),
      .of_forall fun _ => time_neg H.pos _⟩
  have e := (rotate_limit l m hm).const_mul (multiplier k l m)
  rw [multiplier_eq] at e
  exact tendsto_nhds_unique (shift_limit H l hm a b)
    (e.congr' (.of_forall fun x => (transformed H l hm (-x) x).symm))

/-- Both coefficients (B.3) with the factor k^(-3/2+iλ) put back. -/
theorem greenMix_eval (hm : m ≠ 0) (hl : 0 < l) (y : ℝ) :
    greenMix H l y = (k:ℂ)^(-(3/2:ℂ)+ix l)*BD.g l m y := by
  rw [amplitudes H l hl (moment_agreement H l hm) (moment_agreement H (-l) hm)]
  simp [BD.a,ix]

/-- (B.1)–(B.4), starting at the two ordered integrals with the full
source. The clock coefficient is c times (B.3), independently of the
branch at the open vertex. The local part is subtracted in `reads`. -/
theorem soft_mixing (hm : m ≠ 0) (hl : 0 < l) (c : ℂ)
    {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
    (ha : Tendsto (fun i => (C i).a) f atBot)
    (hb : Tendsto (fun i => (C i).b) f future) :
    let F := total k l m c (-1) (by norm_num)
    let G := total k l m c 1 (by norm_num)
    let A := fun y => (k:ℂ)^(-(3/2:ℂ)+ix l)*BD.g l m y
    ∃ P Q : Wave, reads k l m c A P ∧ reads k l m c A Q ∧
      ∀ x : ℝ, x < 0 →
        Tendsto (fun i => plus H.kernel (C i).a (C i).b F G x) f (𝓝 (P x)) ∧
        Tendsto (fun i => minus H.kernel (C i).a (C i).b F G x) f (𝓝 (Q x)) := by
  have e := late_sk H l c hm (mode_eq H.pos hm H.free H.field).1 C ha hb
  rw [show greenMix H l = _ from funext (greenMix_eval H l hm hl)] at e
  exact e

end Clock.Bulk.SoftRetarded
