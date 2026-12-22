module
public import MWZ.CutExact
/-! Rotate x=-Kη to ρx on either branch. Include the Jacobian, the
gradient's two extra powers, and the rotated finite-part subtraction. -/
open Complex MeasureTheory Filter Set Clock Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
variable {e x : ℝ} {j : ℂ} (E : End)
def slope (j : ℂ) (e : ℝ) := 1-j*e
def density (j X : ℂ) :=
  X^(s E.w-1) * exp (-(j*X)) *
    (E.u*(1+j*X/2)^2 + E.v * (X^2/4*((1+j*X/2)^2-(X/2)^2)))
def raw (j : ℂ) : InIn.Reg := fun e r =>
  (∫ x in r..r⁻¹, slope j e * density E j (slope j e*x)) +
  E.u*((slope j e*r)^s E.w / s E.w)

lemma direction (hj : branch j) (e : ℝ) :
    slope j e ≠ 0 ∧ j*slope j e = tilt j e ∧ j^2 = -1 ∧ j.re = 0 ∧ j.im ≠ 0 := by
  have re : j.re = 0 := by rcases hj with rfl|rfl <;> simp
  have sq : j^2 = -1 := by rcases hj with rfl|rfl <;> simp [I_sq]
  refine ⟨ne_of_apply_ne Complex.re (by simp [slope,re]),?_,sq,re,?_⟩
  · unfold slope tilt
    linear_combination -(e:ℂ)*sq
  · rcases hj with rfl|rfl <;> simp

theorem damping (hj : branch j) (e x : ℝ) :
    ‖exp (-(j*(slope j e*x)))‖ = Real.exp (-e*x) := by
  rw [← mul_assoc,(direction hj e).2.1,norm_exp]
  simp [tilt,(direction hj e).2.2.2.1]

lemma sep {z : ℂ} (hz : z ≠ 0) (hx : 0 < x) (a : ℂ) :
    (z*x)^a = z^a * (x:ℂ)^a := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hz (ofReal_ne_zero.mpr hx.ne')),
    cpow_def_of_ne_zero hz,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    log_mul_ofReal x hx z hz,← ofReal_log hx.le,add_mul,Complex.exp_add,mul_comm]

lemma rotate (hj : branch j) (e : ℝ) (hx : 0 < x) :
    slope j e * density E j (slope j e*x) =
      (slope j e)^s E.w * E.u * vertex E.w leg (tilt j e) x +
      ((slope j e)^s E.w * slope j e^2 * E.v) * diff E.w (tilt j e) x := by
  obtain ⟨hn,h,h2,_⟩ := direction hj e
  have f : slope j e ^ s E.w = slope j e * slope j e ^ (s E.w-1) := by
    conv_rhs => lhs; rw [← cpow_one (slope j e)]
    rw [← cpow_add _ _ hn,show 1+(s E.w-1)=s E.w by ring]
  rw [density,sep hn hx,contract _ _ h2,← mul_assoc j,h,InIn.vertex,leg,diff,InIn.M,f]
  ring

lemma split (hj : branch j) (e : ℝ) {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    raw E j e r = (slope j e)^s E.w * E.u * hard E.w leg j e r +
      ((slope j e)^s E.w * slope j e^2 * E.v) * derivative E.w j e r := by
  obtain ⟨a,b⟩ := E.integrable j e r hr hs
  rw [raw,sep (direction hj e).1 hr]
  rw [intervalIntegral.integral_congr (fun x hx => rotate E hj e (pos hr hs hx))]
  rw [intervalIntegral.integral_add (a.const_mul _) (b.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hard,fp,derivative]
  ring

lemma continuous_factor {f : Wave} (hf : ContinuousAt f 0) :
    Evaluates (fun e _ => f e) (f 0) :=
  ⟨f,fun _ _ => tendsto_const_nhds,hf.tendsto.mono_left nhdsWithin_le_nhds⟩

theorem evaluate (hj : branch j) :
    Evaluates (raw E j) (E.answer j) := by
  obtain ⟨_,_,sq,re,im⟩ := direction hj 0
  have sc : ContinuousAt (slope j) 0 := by unfold slope; fun_prop
  have c := sc.cpow (continuousAt_const (y := s E.w))
    (mem_slitPlane_iff.mpr (.inl (by simp [slope])))
  have u := (continuous_factor (c.mul (continuousAt_const (y := E.u)))).mul
    (InIn.evaluate E.w leg (1/4) 0 j re im (by intro;unfold leg;ring))
  have d := (continuous_factor ((c.mul (sc.pow 2)).mul (continuousAt_const (y := E.v)))).mul
    (diff_eval E.w j re im)
  have h := u.add d
  have f : slope j 0 = 1 := by simp [slope]
  simp only [Pi.mul_apply,Pi.pow_apply,f,one_cpow,one_pow,one_mul,dv_eq E.w j sq] at h
  rw [End.answer,add_mul,mul_assoc E.v]
  exact h.congr (fun e r hr hs => (split E hj e hr hs).symm)
end MWZ.Ray
