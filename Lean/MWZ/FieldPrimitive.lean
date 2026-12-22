module
public import MWZ.FieldDensity
/-! A finite-window identity between the actual current vertices.
No Wightman weight, analytic continuation or endpoint limit is used. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

def P (z X K G D : ℂ) :=
  2*I*p.Λ*K*(z*G-D)+p.BG*(z+ix p.l)*X*K^2
def dP (z W X K r G D F : ℂ) :=
  2*I*p.Λ*(r*(z*G-D)+K*(z*D-(F+3*D-(W+z*(3-z))*G)))+
    p.BG*(z+ix p.l)*X*(2*K*r-ix p.l*K^2)

lemma identity (z : ℂ) (hz : z*(3-z) = (p.m:ℂ)^2+9/4)
    (W X K r G D : ℂ) :
    (z-3)*P p z X K G D + dP p z W X K r G D (drive p X K r) =
    diff p z W X K r G D := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  have a := alpha_eq p z hz
  simp only [P,dP,diff,orig,rot,pair,shift,slope,drive,← a,ix]
  field_simp
  ring_nf
  simp only [show I^3 = -I by rw [pow_succ,I_sq];ring,I_sq]
  ring

def X := Bulk.power (-ix p.l)
def rhsMix (U : Leg) : Wave := fun x => drive p (X p x) (U.f x) (x * U.v x)
def primitive (z : ℂ) (U : Leg) (G V : Wave) : Wave := fun x =>
  Bulk.power z x/(x:ℂ)^3 * P p z (X p x) (U.f x) (G x) (x*V x)
def integrand (z : ℂ) (U : Leg) (G V : Wave) : Wave := fun x =>
  Bulk.power z x/(x:ℂ)^4 *
    diff p z ((U.k*x)^2) (X p x) (U.f x) (x*U.v x) (G x) (x*V x)

variable {z : ℂ} (U : Leg) (G : Sol U.k z (rhsMix p U))
lemma derivativeP {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun t => P p z (X p t) (U.f t) (G.f t) (t*G.v t))
      (dP p z ((U.k*x)^2) (X p x) (U.f x) (x*U.v x)
        (G.f x) (x*G.v x) (rhsMix p U x) / x) x := by
  have q : HasDerivAt (X p) (-ix p.l*X p x/x) x := power_deriv _ _ hx
  have n := ofReal_ne_zero.mpr hx.ne
  have v := (dreal x).mul (G.second _ hx)
  have h := ((U.free.d x hx).const_mul (2*I*p.Λ)).mul (((G.first x hx).const_mul z).sub v)
  have a := (q.const_mul (p.BG*(z+ix p.l))).mul ((U.free.d x hx).pow 2)
  apply (h.add a).congr_deriv
  simp only [dP,potential,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem derivative (hz : z*(3-z) = (p.m:ℂ)^2+9/4)
    {x : ℝ} (hx : x < 0) :
    HasDerivAt (primitive p z U G.f G.v) (integrand p z U G.f G.v x) x := by
  have n := ofReal_ne_zero.mpr hx.ne
  have f := (power_deriv z x hx).div ((dreal x).pow 3) (pow_ne_zero _ n)
  apply (f.mul (derivativeP p U G hx)).congr_deriv
  rw [integrand,← identity p z hz,rhsMix]
  simp only [Pi.pow_apply,Pi.div_apply]
  field_simp
  ring

lemma poly (z : ℂ) (a b r d e f : ℝ → ℂ)
        (ha : ContinuousOn a (Iio (0:ℝ))) (hb : ContinuousOn b (Iio (0:ℝ)))
        (hr : ContinuousOn r (Iio (0:ℝ))) (hd : ContinuousOn d (Iio (0:ℝ)))
        (he : ContinuousOn e (Iio (0:ℝ))) (hf : ContinuousOn f (Iio (0:ℝ))) :
        ContinuousOn (fun x => diff p z (a x) (b x) (r x) (d x) (e x) (f x)) (Iio (0:ℝ)) := by
      unfold diff orig rot pair shift slope
      fun_prop
theorem integral (hz : z*(3-z) = (p.m:ℂ)^2+9/4)
    {a b : ℝ} (ha : a<0) (hb : b<0) :
    (∫ x in a..b, integrand p z U G.f G.v x) =
       primitive p z U G.f G.v b - primitive p z U G.f G.v a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hx =>
    derivative p U G hz (negInterval ha hb hx))
  have Xc : Bulk.Reg (X p) := fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
  have C : Bulk.Reg (Bulk.power z) :=
    fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
  have K := U.cf
  have V := U.cv
  have F := G.cont
  have R : Bulk.Reg G.v := fun x hx => (G.second _ hx).continuousAt.continuousWithinAt
  have J : Bulk.Reg (fun x : ℝ => (x:ℂ)) := continuous_ofReal.continuousOn
  have D := C.div (J.pow 4) fun x hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  have A : Bulk.Reg (integrand p z U G.f G.v) := by
    apply D.mul
    exact poly p z _ _ _ _ _ _ ((continuousOn_const.mul J).pow 2) Xc K (J.mul V) F (J.mul R)
  exact (A.mono (negInterval ha hb)).intervalIntegrable

end MWZ.Fields
