module
public import MWZ.ExchangePinchGap
/-! Vanishing SK data at the final end for the charged Green identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window (Model)
open MWZ.Triad MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeSqueezed (quad_leg vel_leg axis times)
open MWZ.ExchangeLate (regPow)
variable {U : Wave} {M : ℝ}
include s

lemma quad_vanish (a : Bool) (v : ℝ) (u : ∀ t, ‖U t‖ ≤ M*‖(t:ℂ)‖^2) :
    Tendsto (fun t => Bulk.power (Δ v) t / (t:ℂ)^3 * U t * hard p R a F t) future (𝓝 0) := by
  obtain ⟨B,k,m⟩ := s.bound a
  have n : 0≤M := by simpa using le_trans (norm_nonneg _) (u 1)
  have l : Tendsto (fun t : ℝ => (-t)^(1/2:ℝ)) future (𝓝 0) := by
    have t : Tendsto (fun t : ℝ => -t) future (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)) (a:=0))).neg
    simpa using! (Real.continuousAt_rpow_const 0 (1/2) (.inr (by norm_num))).tendsto.comp t
  have d := l.mul_const (M * B)
  rw [zero_mul] at d
  apply squeeze_zero_norm' _ d
  filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with t ht
  have z := m t ht
  rw [norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (u t) (norm_nonneg _))
    z (by positivity) (by positivity)).trans_eq
  have y := neg_pos.mpr ht.2
  rw [norm_div,Bulk.power,norm_cpow_eq_rpow_re_of_pos y,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_neg ht.2,show (Δ v).re=3/2 by norm_num [Δ,ix],
    show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add y,Real.rpow_one]
  field_simp [ht.2.ne]

lemma X_zero (v : ℝ) : Tendsto (X p F R v) future (𝓝 0) := by
  have term (a : Bool) := quad_vanish s a v
    (U:=fun t => (Dyson.leg R a).f t-extNorm R) (quad_leg a R)
  have k := ((term true).sub (term false)).add ((line_gap s v).const_mul (extNorm R))
  rw [mul_zero,sub_zero,add_zero] at k
  apply k.congr
  intro t
  unfold X Xone
  ring

lemma L_zero (v : ℝ) : Tendsto (times (L p F R v)) future (𝓝 0) := by
  have term (a : Bool) := quad_vanish s a v
    (U:=fun t => (t:ℂ)*(Dyson.leg R a).v t) (vel_leg a R)
  have k := (term false).sub (term true)
  rw [sub_zero] at k
  apply k.congr
  intro t
  unfold times L Lone lhs
  ring

lemma regular_pair (v : ℝ) : Reg (X p F R v) ∧ Reg (L p F R v) := by
  have y (a : Bool) : Reg (Lone p F R v a) :=
    (((metric 3).mul (regPow _)).mul (Dyson.leg R a).cv).mul (s.reg a)
  have z (a : Bool) : Reg (Xone p F R v a) :=
    (((regPow _).div (continuous_ofReal.pow _).continuousOn
      (fun _ h => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp h).ne))).mul
        (Dyson.leg R a).cf).mul (s.reg a)
  exact ⟨(z true).sub (z false),(y true).sub (y false)⟩

lemma continuous_pair (v e : ℝ) :
    Reg (companion (Δ v) (X p F R v) (L p F R v) e) := by
  obtain ⟨u,y⟩ := regular_pair s v
  have d : Continuous (D e) := by unfold D InIn.damping;fun_prop
  have f : Continuous (D' e) := by unfold D';fun_prop
  exact ((continuousOn_const.mul (d.continuousOn.mul u)).sub
    ((continuous_const.mul continuous_ofReal).continuousOn.mul (d.continuousOn.mul y))).add
    (((continuous_const.mul continuous_ofReal).mul f).continuousOn.mul u)

lemma future_pair (v e : ℝ) :
    Tendsto (fun t => D e t * X p F R v t) future (𝓝 0) ∧
    Tendsto (companion (Δ v) (X p F R v) (L p F R v) e) future (𝓝 0) := by
  have d := (show Continuous (D e) by unfold D InIn.damping;fun_prop).continuousWithinAt
    (s:=Iio (0:ℝ)) (x:=0)
  have f := (show Continuous (D' e) by unfold D';fun_prop).continuousWithinAt
    (s:=Iio (0:ℝ)) (x:=0)
  have x := X_zero s v
  have l := L_zero s v
  have r := d.tendsto.mul x
  rw [mul_zero] at r
  refine ⟨r,?_⟩
  have h := ((r.const_mul (2*Δ v-3)).sub ((d.tendsto.mul l).const_mul 2)).add
    (((axis.const_mul 2).mul f.tendsto).mul x)
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr
  intro t
  unfold companion times
  ring

end MWZ.ExchangePinch
