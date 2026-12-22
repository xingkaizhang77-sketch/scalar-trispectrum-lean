module
public import MWZ.SwitchingLimit
/-! Differential equation and Wronskian of the two analytic BD modes in logarithmic time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable {k m : ℝ} (hk : 0<k) (hm : m≠0)
lemma first_der {f : ℂ → State} {r : State} {z : ℂ} (d : HasDerivAt f r z) :
    HasDerivAt (fun z => (f z).1) r.1 z := d.fst
lemma second_der {f : ℂ → State} {r : State} {z : ℂ} (d : HasDerivAt f r z) :
    HasDerivAt (fun z => (f z).2) r.2 z := d.snd
include hk hm
lemma pos_slope (z : ℂ) :
    deriv (LogPlane.pos k m) z =
      (continueMode k m (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m) z).2 :=
  (first_der (eqn (BD.Schlafli.free hk hm) z)).deriv

lemma neg_slope (z : ℂ) :
    deriv (LogPlane.neg k m) z =
      -I * (continueMode k m (BD.Schlafli.vacuum hk hm).v (BD.Schlafli.vacuum hk hm).dv z).2 :=
  (((first_der (eqn (BD.Schlafli.vacuum hk hm).negative z))).const_mul (-I)).deriv

lemma pos_ode (z : ℂ) :
    HasDerivAt (deriv (LogPlane.pos k m))
      (3*deriv (LogPlane.pos k m) z - LogPlane.V k m z*LogPlane.pos k m z) z := by
  rw [funext (pos_slope hk hm)]
  exact (second_der (eqn (BD.Schlafli.free hk hm) z))

lemma neg_ode (z : ℂ) :
    HasDerivAt (deriv (LogPlane.neg k m))
      (3*deriv (LogPlane.neg k m) z - LogPlane.V k m z*LogPlane.neg k m z) z := by
  rw [funext (neg_slope hk hm)]
  apply (((second_der (eqn (BD.Schlafli.vacuum hk hm).negative z))).const_mul (-I)).congr_deriv
  let H := BD.Schlafli.vacuum hk hm
  let Y := continueMode k m H.v H.dv z
  change -I * (3*Y.2 - LogPlane.V k m z*Y.1) =
    3 * (-I * Y.2) - LogPlane.V k m z * (-I * Y.1)
  ring

lemma jump (z : ℂ) :
    deriv (LogPlane.pos k m) z * LogPlane.neg k m z -
    deriv (LogPlane.neg k m) z * LogPlane.pos k m z = -I * (eta z)^3 := by
  let P := LogPlane.pos k m
  let Q := LogPlane.neg k m
  have r := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    ((((pos_diff k m).deriv.mul (neg_diff k m)).sub ((neg_diff k m).deriv.mul (pos_diff k m))) :
      Differentiable ℂ (fun z => deriv P z*Q z - deriv Q z*P z))
  have s := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (show Differentiable ℂ (fun z => -I * (eta z)^3) by unfold eta; fun_prop)
  have l : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.mp ht).ne'
  apply congrFun (r.eq_of_frequently_eq s (l.frequently (Eventually.of_forall _).frequently)) z
  intro x
  let H := BD.Schlafli.vacuum hk hm
  have c := H.wronskian (time x) (negative x)
  change deriv (LogPlane.pos k m) x * LogPlane.neg k m x -
    deriv (LogPlane.neg k m) x * LogPlane.pos k m x = _
  rw [pos_slope hk hm,neg_slope hk hm]
  change (continueMode k m H.u H.du x).2*(-I*(continueMode k m H.v H.dv x).1)-
    -I*(continueMode k m H.v H.dv x).2*(continueMode k m H.u H.du x).1 = -I * (eta x)^3
  rw [continue_real H.free,continue_real H.negative,eta_time]
  simp only [dataAt]
  linear_combination -I * (time x:ℂ) * c
end MWZ.Switching
