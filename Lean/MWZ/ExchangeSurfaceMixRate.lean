module
public import MWZ.ExchangeModeDecay
public import Clock.BDModeReverse
public import MWZ.ExchangeBoxInner

/-! The charged hard leg and incoming heavy mode have the same early
frequency. Extracting the first oscillating primitive gives a quadratic
decay estimate for the missing past tail. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurfaceMix
open ExchangeMode Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave}

def drift (r s : ℝ) (u du : Wave) (x : ℝ) :=
  du x/x - u x/(x:ℂ)^2 - freq r s*(u x/x)

lemma drift_decay (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) : Decay 2 (drift r s u du) := by
  have a : Decay 2 (fun x => Initial.demod r s u du (-x)) :=
    (Initial.reverse_decay hu bd hr hs).comp_tendsto tendsto_neg_atBot_atTop
  apply ((a.timesBound (boundedPhase (u:=I*r*s) (by simp))).scale (2*I*r*s)).change
  intro x _
  simp only [Initial.demod,← mul_assoc,← exp_add,ofReal_neg,mul_neg,add_neg_cancel,
    exp_zero,one_mul,Initial.D,Initial.H,Initial.J,freq,neg_neg,neg_sq,drift]
  have se : (s:ℂ)^2=1 := by exact_mod_cast hs
  have rn := ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring_nf
  simp only [se]
  ring

def src (l r s : ℝ) (hs : s^2=1) := phaseSource l r (s:ℂ) (by exact_mod_cast hs)

lemma sreg (l r s : ℝ) (hs : s^2=1) : Bulk.Reg (src l r s hs) :=
  ccharge ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l 1)
    (external r s (by exact_mod_cast hs))

lemma unit (l : ℝ) : pastBound (power (ix l)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simp [ix]

lemma spast (l r s : ℝ) (hs : s^2=1) : pastBound (fun x : ℝ => src l r s hs x / x) := by
  have h := (light_incoming r s (extNorm r) (by exact_mod_cast hs)).1
  apply Decay.bound
  apply (((Decay.zero h).timesBound (unit l)).scale (-I)).change
  intro x _
  simp only [src,phaseSource,Bulk.external,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

def remPast (l r s : ℝ) (hs : s^2=1) (u : Wave) (x : ℝ) :=
  (∫ t in x..(-1:ℝ), density u (src l r s hs) t) - SoftRetarded.past (-1) u (src l r s hs)

variable (l : ℝ)

lemma remPast_d (hu : Free r (Δ m) u du) (hs : s^2=1) {x : ℝ} (hx : x < 0) :
    HasDerivAt (remPast l r s hs u) (-density u (src l r s hs) x) x := by
  have h := density_cont hu (sreg l r s hs)
  exact (intervalIntegral.integral_hasDerivAt_left ((h.mono (negInterval hx
    (show (-1:ℝ)<0 by norm_num))).intervalIntegrable (μ:=volume))
    (h.stronglyMeasurableAtFilter isOpen_Iio x hx) (h.continuousAt (Iio_mem_nhds hx))).sub_const _

lemma remPast_both (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) : Decay 2 (remPast l r s hs u) ∧
    Decay 3 (fun x : ℝ => remPast l r s hs u x - (-I*extNorm r)/2 *
      ((Bulk.power (ix l) x * exp (freq r s*x) * (u x/x)) / (x:ℂ)^2)) := by
  let k := freq r s
  let C := -I*extNorm r
  let Y (x : ℝ) := u x / x
  let Z (x : ℝ) := power (ix l) x * exp (k*x)
  let A (x : ℝ) := Z x * Y x
  let P (x : ℝ) := C/2 * (A x / (x:ℂ)^2)
  have hZ := ((Decay.zero (boundedPhase (u:=k) (by simp [k,freq]))).timesBound (unit l)).bound
  have hA : Decay 0 A := (Decay.zero bd.incoming.1).timesBound hZ
  have hP : Decay 2 P := (hA.division 2).scale (C/2)
  have hY (x : ℝ) (hx : x < 0) :
      HasDerivAt Y (drift r s u du x + k*Y x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply ((hu.d x hx).div (dreal x) hn).congr_deriv
    simp only [drift,k,Y]
    field_simp
    ring
  have hAx (x : ℝ) (hx : x < 0) : HasDerivAt A
      (ix l*A x/x + 2*k*A x + Z x*drift r s u du x) x := by
    apply (((power_deriv (ix l) x hx).mul ((dreal x).const_mul k).cexp).mul (hY x hx)).congr_deriv
    simp only [A,Z,Pi.mul_apply]
    ring
  have q : Tendsto (remPast l r s hs u) atBot (𝓝 0) := by
    unfold remPast
    simpa only [sub_self] using ((SoftRetarded.incoming_integral (show (-1:ℝ)<0 by norm_num)
      hu bd.incoming.1 (sreg l r s hs) (spast l r s hs)).sub_const
        (SoftRetarded.past (-1) u (src l r s hs)))
  let G (x : ℝ) := -(C/2) * (ix l * (A x / (x:ℂ)^3) +
    Z x * (drift r s u du x / (x:ℂ)^2))
  have g : Decay 3 G := (((hA.division 3).scale (ix l)).add
    ((((drift_decay hu bd hr hs).division 2).lower (show 3≤4 by decide)).timesBound hZ)).scale (-(C/2))
  have d (x : ℝ) (hx : x<0) :
      HasDerivAt (fun t => remPast l r s hs u t - P t) (G x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply ((remPast_d l hu hs hx).sub (((hAx x hx).div ((dreal x).pow 2)
      (pow_ne_zero 2 hn)).const_mul (C/2))).congr_deriv
    have e : density u (src l r s hs) x = C * (1-k*x) * A x / (x:ℂ)^3 := by
      simp only [density,src,phaseSource,external,light,plane,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
        C,k,A,Z,Y,freq]
      field_simp
      ring
    rw [e]
    simp only [G,Pi.pow_apply]
    field_simp
    ring
  have j := tail_est d (by simpa only [sub_zero] using q.sub hP.vanish) (by decide : 0<2) g
  refine ⟨(j.add hP).change fun _ _ => sub_add_cancel _ _,?_⟩
  let B := -(C/2)*ix l/(2*k)
  let Q (x : ℝ) := B*(A x/(x:ℂ)^3)
  have hQ : Decay 3 Q := (hA.division 3).scale B
  let R (x : ℝ) := -(C/2) * (Z x * (drift r s u du x / (x:ℂ)^2)) -
    B * ((ix l-3)*(A x/(x:ℂ)^4) + Z x * (drift r s u du x / (x:ℂ)^3))
  have hD := drift_decay hu bd hr hs
  have hR : Decay 4 R := (((hD.division 2).timesBound hZ).scale (-(C/2))).sub
    ((((hA.division 4).scale (ix l-3)).add
    (((hD.division 3).lower (show 4≤5 by decide)).timesBound hZ)).scale B)
  have dk : k ≠ 0 := by
    have sn : s ≠ 0 := fun t => by simp [t] at hs
    simp [k,freq,hr.ne',sn]
  have dd (x : ℝ) (hx : x<0) :
      HasDerivAt (fun t => remPast l r s hs u t - P t - Q t) (R x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply ((d x hx).sub (((hAx x hx).div ((dreal x).pow 3)
      (pow_ne_zero 3 hn)).const_mul B)).congr_deriv
    simp only [G,R,B,Pi.pow_apply]
    field_simp
    ring
  have jj := tail_est dd (by simpa only [sub_zero] using j.vanish.sub hQ.vanish)
    (by decide : 0<3) hR
  exact (jj.add hQ).change fun _ _ => sub_add_cancel _ _

lemma remPast_decay (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) : Decay 2 (remPast l r s hs u) :=
  (remPast_both l hu bd hr hs).1

end MWZ.ExchangeSurfaceMix
