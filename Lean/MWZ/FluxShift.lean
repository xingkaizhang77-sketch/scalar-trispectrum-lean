module
public import MWZ.FluxEnd
public import Clock.SoftRetardedMatch
import all Clock.SoftRetardedShift
/-! The Mellin shift for a test leg of either sign. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open SoftRetarded InIn
variable {k m a : ℝ} (l : ℝ) (s : ℂ) (hs : s^2=1)
def shifted (k l m : ℝ) (s : ℂ) (hs : s^2=1) : Wave :=
  (I*χ 1 l m*(2*ix (-l))) • ((shiftWindow l m).P*vel (external k s hs).v)

lemma shift_reg : Reg (shifted k l m s hs) :=
  ((shiftWindow l m).cp.mul (cvel (external k s hs).cv)).const_smul _

def solution (k l m : ℝ) (s : ℂ) (hs : s^2=1) :
    Sol k (Δ m) (bareSource l k s hs - shifted k l m s hs) where
  f := (I*χ 1 l m) • ((shiftWindow l m).P*(external k s hs).f)
  v := (I*χ 1 l m) • rate (shiftWindow l m) (external k s hs)
  first x hx := ((phase_source (shiftWindow l m) (external k s hs) x hx).1).const_mul _
  second x hx := by
    apply ((phase_source (shiftWindow l m) (external k s hs) x hx).2).const_mul (I*χ 1 l m) |>.congr_deriv
    have e := coeff_id (m := m) l
    have hn := ofReal_ne_zero.mpr hx.ne
    simp only [bareSource,SoftRetarded.source,zero_mul,add_zero,shiftWindow,Cutoffs.window,shifted,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply]
    rw [show (external k s hs).k = (k:ℂ) from rfl]
    field_simp
    linear_combination Bulk.power (ix (-l)) x*(external k s hs).f x * e
  cf := (source_reg _ _ _ _).sub (shift_reg _ _ _)

variable {u du : Wave}
theorem future_shift (hu : Free k (Δ m) u du) (hm : m ≠ 0) :
    Tendsto (fun x => bracket (solution k l m s hs) u du x -
      bracket (vacuumPart (k := k) (m := m) l) u du x) future (𝓝 0) := by
  obtain ⟨h,g⟩ := free_control hu hm (-1)
  have j := light_jet k s (extNorm k) hs
  have a := (phase_bounded (-l)).times ((j.value.const_mul_left (ix (-l))).add j.slope)
  have b := (phase_bounded (-l)).times j.value
  have w := ((small_flux h a).sub (small_flux g b)).const_mul (I*χ 1 l m)
  rw [sub_zero,mul_zero] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp ht).ne
  simp only [bracket,solution,external,shiftWindow,Cutoffs.window,rate,Bulk.logDeriv,
    Pi.smul_apply,smul_eq_mul,Pi.mul_apply,vacuumPart,particular,localTerm,
    show SoftRetarded.weight (-l) m I (extNorm k) = I*χ 1 l m*extNorm k by
      simp only [SoftRetarded.weight,χ,ofReal_one,neg_neg,ofReal_neg,neg_sq];ring]
  field_simp
  ring

def bare (k l m : ℝ) (s : ℂ) (hs : s^2=1) (u du : Wave) (a : ℝ) :=
  SoftRetarded.coeff (vacuumPart (k := k) (m := m) l) a 0 u du (bareSource l k s hs)
def whole (k l m : ℝ) (s : ℂ) (hs : s^2=1) (u du : Wave) :=
  past (-1) u (bareSource l k s hs) + bare k l m s hs u du (-1)

lemma bare_late (hu : Free k (Δ m) u du) (hm : m ≠ 0) (ha : a < 0) :
    Tendsto (fun t => (∫ x in a..t, density u (bareSource l k s hs) x) -
      bracket (vacuumPart (k := k) (m := m) l) u du t)
      future (𝓝 (bare k l m s hs u du a)) :=
  coeff_limit _ hm hu (source_reg _ _ _ _)
    (residual_quad (U := external k s hs) (light_jet k s (extNorm k) hs) k (-l) m I 0) ha

lemma shifted_late (hu : Free k (Δ m) u du) (hm : m ≠ 0) (ha : a < 0) :
    Tendsto (fun t => ∫ x in a..t, density u (shifted k l m s hs) x) future
      (𝓝 (bare k l m s hs u du a + bracket (solution k l m s hs) u du a)) := by
  have h := ((bare_late l s hs hu hm ha).sub (future_shift l s hs hu hm)).add_const
    (bracket (solution k l m s hs) u du a)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b := bracket_diff (solution k l m s hs) hu a t ha ht
  rw [show density u (bareSource l k s hs - shifted k l m s hs) =
        fun x => density u (bareSource l k s hs) x - density u (shifted k l m s hs) x from by
      ext x : 1; simp only [density,Pi.sub_apply];ring,
    intervalIntegral.integral_sub
      (((density_cont hu (source_reg _ _ _ _)).mono (negInterval ha ht)).intervalIntegrable)
      (((density_cont hu (shift_reg _ _ _)).mono (negInterval ha ht)).intervalIntegrable)] at b
  linear_combination b

variable {r : ℝ}
lemma past_shift (hr : (r:ℂ)=s) (hv : Incoming k r u du) :
    Tendsto (bracket (solution k l m s hs) u du) atBot (𝓝 0) := by
  subst s
  have e := (early_zero (-l) (light_incoming k r (extNorm k) hs) hv).const_mul (I*χ 1 l m)
  rw [mul_zero] at e
  apply e.congr'
  refine .of_forall fun t => ?_
  simp only [bracket,solution,shiftWindow,external,Cutoffs.window,Pi.smul_apply,smul_eq_mul,
    rate,earlyBracket,Pi.mul_apply]
  ring

theorem bare_past (hr : (r:ℂ)=s) (hu : Free k (Δ m) u du) (hm : m ≠ 0)
    (hv : Incoming k r u du) :
    Tendsto (bare k l m s hs u du) atBot (𝓝 (whole k l m s hs u du)) := by
  subst s
  have b : (-1:ℝ)<0 := by norm_num
  apply ((incoming_integral b hu hv.1 (source_reg _ _ _ _) (early l k r hs)).add_const
    (bare k l m r hs u du (-1))).congr'
  filter_upwards [eventually_lt_atBot 0] with a ha
  apply tendsto_nhds_unique _ (bare_late l r hs hu hm ha)
  apply ((bare_late l r hs hu hm b).const_add _).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← add_sub_assoc,intervalIntegral.integral_add_adjacent_intervals]
  · exact ((density_cont hu (source_reg _ _ _ _)).mono (negInterval ha b)).intervalIntegrable
  · exact ((density_cont hu (source_reg _ _ _ _)).mono (negInterval b ht)).intervalIntegrable
end MWZ.Flux
