module
public import MWZ.OriginalExchange
public import Clock.CollapsedEndpoints

/-! Exact original-variable IBP before any large-mass limit. The
mixed derivative of a time-ordered kernel uses the weak derivative,
including the seam. All surface terms are shown explicitly. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

def lightMode (U : Leg) : Mode := ⟨U.f, vel U.v⟩
def surface (U : Leg) (H : Mode) (x : ℝ) := -U.v x * H.val x / (x:ℂ)^2
def density (U : Leg) (H : Mode) :=
  measureVertex (grad (-U.k^2) (lightMode U) H)

variable (U : Leg) {H : Mode} {a b u : ℝ}

theorem eom (h : CorrectDot H) {x : ℝ} (hx : x < 0) :
    HasDerivAt (surface U H) (density U H x) x := by
  have n := ofReal_ne_zero.mpr hx.ne
  apply ((((U.free.dd x hx).neg.mul (h x hx)).div ((dreal x).pow 2)
    (pow_ne_zero _ n))).congr_deriv
  simp only [InIn.potential,density,measureVertex,grad,lightMode,vel,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp
  ring

lemma continuous_density (h : CorrectDot H) (j : Reg H.dot) : Reg (density U H) := by
  have r : Reg U.f := fun x hx => (U.free.d x hx).continuousAt.continuousWithinAt
  have v : Reg U.v := fun x hx => (U.free.dd x hx).continuousAt.continuousWithinAt
  have g : Reg H.val := fun x hx => (h x hx).continuousAt.continuousWithinAt
  exact (((cvel v).mul j).neg.sub ((continuousOn_const.mul
    (continuous_ofReal.pow 2).continuousOn).mul (r.mul g))).div
    (continuous_ofReal.pow 4).continuousOn fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)

theorem ibp (ha : a < 0) (hb : b < 0) (h : CorrectDot H) (j : Reg H.dot) :
    (∫ x in a..b, density U H x) = surface U H b - surface U H a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => eom U h (InIn.negInterval ha hb hx))
    (((continuous_density U h j).mono (InIn.negInterval ha hb)).intervalIntegrable)

theorem future_zero (h : Falls 4 (vel U.v)) (g : Falls 3 H.val) :
    Tendsto (surface U H) future (𝓝 0) := by
  obtain ⟨C,hC⟩ := (h.mul g).est.bound
  have rt : Tendsto rootTime future (𝓝 0) := by
    simpa [Function.comp_def,rootTime] using (Real.continuous_sqrt.comp continuous_neg).continuousAt
      (x := (0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  apply squeeze_zero_norm' _ (show Tendsto (fun x => C * rootTime x) future (𝓝 0) by
    simpa using rt.const_mul C)
  filter_upwards [self_mem_nhdsWithin,hC] with x hx hb
  have hn : x < 0 := hx
  have e : surface U H x = vel U.v x * H.val x / (x:ℂ)^3 := by
    have n := ofReal_ne_zero.mpr hn.ne
    unfold surface vel
    field_simp
  rw [e,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hn,div_le_iff₀ (pow_pos (neg_pos.mpr hn) _)]
  simp only [norm_pow,Real.norm_eq_abs,rootTime,abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  refine hb.trans (le_of_eq ?_)
  change C * Real.sqrt (-x) ^ (4+3) = C * Real.sqrt (-x) * (-x)^3
  nth_rw 3 [← Real.sq_sqrt (neg_nonneg.mpr hn.le)]
  ring


def residual (c l : ℂ) (U : Leg) (H : Mode) := fun t =>
  (2*c*l) * ((lightMode U).dot t * H.val t)

theorem mixing_ibp (ha : a < 0) (hb : b < 0) (h : CorrectDot H) (j : Reg H.dot)
    (c l : ℂ) :
    (∫ x in a..b, measureVertex (mixing c l (-U.k^2) (lightMode U) H) x) =
      (∫ x in a..b, measureVertex (residual c l U H) x) -
        I * (surface U H b - surface U H a) := by
  have e : measureVertex (mixing c l (-U.k^2) (lightMode U) H) =
      fun x => measureVertex (residual c l U H) x - I*density U H x := by
    funext x
    simp only [measureVertex,mixing,residual,density,sub_div,mul_div_assoc]
  have v : Reg U.v := fun x hx => (U.free.dd x hx).continuousAt.continuousWithinAt
  have g : Reg H.val := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have f : Reg (measureVertex (residual c l U H)) :=
    (continuousOn_const.mul ((cvel v).mul g)).div (continuous_ofReal.pow 4).continuousOn
      fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  have s := InIn.negInterval ha hb
  have z : Reg (fun x => I*density U H x) := continuousOn_const.mul (continuous_density U h j)
  simp only [e, intervalIntegral.integral_sub (f.mono s).intervalIntegrable
    (z.mono s).intervalIntegrable,intervalIntegral.integral_const_mul,ibp U ha hb h j]

theorem early_zero (r s l : ℝ) (hs : (s:ℂ)^2 = 1) {e m k : ℝ} (he : 0 < e)
    (hm : 0 < m) (hk : 0 < k) (flip : Bool) :
    Tendsto (fun T : ℝ => (Real.exp (-e*T):ℂ) *
      surface (external r s hs) (massive l m k flip) (-T)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := BD.Schlafli.global_bound hm.ne'
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℝ)/2-1) e he).const_mul
    (‖(r:ℂ)‖^2 * ‖extNorm r‖ * C)
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [eventually_gt_atTop 0] with T hT
  have ph (z : ℝ) : ‖power (ix z) (-T)‖ = 1 := by
    rw [power,norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp [ix]
  have h : ‖(massive l m k flip).val (-T)‖ ≤ T^((3:ℝ)/2)*C := by
    have b : ‖BD.Schlafli.mode k m (-T)‖ ≤ T^((3:ℝ)/2)*C := by
      rw [BD.Schlafli.mode,norm_mul,power,norm_cpow_eq_rpow_re_of_pos (by linarith),neg_neg]
      simp only [div_ofNat_re, re_ofNat]
      exact mul_le_mul_of_nonneg_left (hC _ (by nlinarith)).1 (by positivity)
    cases flip <;> simp [massive,bar,rotateLeg,ph,b]
  have p : ‖plane r s (extNorm r) (-T)‖ = ‖extNorm r‖ := by
    simp [plane,norm_exp]
  simp only [surface,external,light,norm_mul,norm_div,norm_neg,norm_pow,p,norm_real,
    Real.norm_eq_abs,abs_of_pos hT,abs_of_pos (Real.exp_pos _)]
  rw [Real.rpow_sub_one hT.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) (Real.exp_pos _).le)
  exact le_of_eq (by field_simp)

end MWZ.Original.Bridge

