module
public import MWZ.BDOrderANative

/-! A mixed two-vertex reference arm on a complex SK path. All
derivatives are in z=log(-η). The surface from the derivative mixing
is kept in addition to the Green flux. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
variable {w : Cutoffs} (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v : ℝ)

def S (v : ℝ) (z : ℂ) := exp (Δ v*z)
lemma dS (z : ℂ) : HasDerivAt (S v) (S v z*Δ v) z := by
  apply (((hasDerivAt_id' z).const_mul (Δ v)).cexp).congr_deriv
  simp [S]

def polynomial (p : Model) (j : Vec) (q a : Bool) (v : ℝ) (z : ℂ) :=
  volumeZ z * S v z * exp (ix (Split.freq p q)*z) * lamp a j false z ^ 2

def vertex (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v : ℝ) (z : ℂ) :=
  -(volumeZ z * S v z * slope a j z * mixed g p j q y a z)

def surface (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v : ℝ) (z : ℂ) :=
  BDOrderA.flux a j (S v) (mixed g p j q y a) z -
   (if y then Split.srcCoef p q y/2 * polynomial p j q a v z else 0)

lemma poly_der (z : ℂ) : HasDerivAt (polynomial p j q a v)
    ((Δ v+ix (Split.freq p q)-3)*polynomial p j q a v z +
     2*volumeZ z*S v z*exp (ix (Split.freq p q)*z)*lamp a j false z*slope a j z) z := by
  have h : HasDerivAt (lamp a j false) (slope a j z) z := Switching.light_der _ _ _
  apply ((((vol_der z).mul (dS v z)).mul
    (((hasDerivAt_id' z).const_mul (ix (Split.freq p q))).cexp)).mul (h.pow 2)).congr_deriv
  simp only [polynomial,Pi.mul_apply,Pi.pow_apply]
  ring

lemma differential : Differentiable ℂ (S v) := fun z => (dS v z).differentiableAt

lemma free (hv : v^2=p.m^2) (z : ℂ) :
    Switching.eqOp (LogPlane.V 0 p.m) (S v) z = 0 := by
  have m : deriv (S v) = fun x => S v x*Δ v := funext fun x => (dS v x).deriv
  rw [Switching.eqOp,m,((dS v z).mul_const (Δ v)).deriv,LogPlane.V,
    Fields.mass p (v:=p.m) rfl,←Fields.mass p hv,ofReal_zero]
  ring

lemma src (z : ℂ) :
    interaction p z (.mixing q y) * lamp a j y z =
      Split.srcCoef p q y * exp (ix (Split.freq p q)*z) *
       (if y then -slope a j z else lamp a j false z) := by
  cases q <;> cases y <;>
    simp only [interaction,phaseAt,Split.srcCoef,Split.freq,BDOrderA.slope,ix,
      Bool.false_eq_true,ite_true,ite_false,ofReal_neg] <;> ring_nf

variable {j v} (hj : 0<mag j) (hv : v^2=p.m^2)
include hj hv in
lemma surface_der (z : ℂ) :
    HasDerivAt (surface g p j q y a v) (-(2*Δ v)*vertex g p j q y a v z -
      Split.coefficient p q y v*polynomial p j q a v z) z := by
  have e := flux_der a j 0 (mag j) p.m (differential v)
    (mixed_diff g p (j:=j) q y a) z
  have h : Switching.eqOp (LogPlane.V (mag j) p.m) (mixed g p j q y a) z =
     interaction p z (.mixing q y) * lamp a j y z := mixed_source g a p j hj q y z
  simp only [body,free p v hv,h,src,(dS v z).deriv] at e
  unfold surface
  cases y
  · simp only [Bool.false_eq_true,ite_false,sub_zero]
    apply e.congr_deriv
    simp [BoundaryFlat.vertex,Split.coefficient,polynomial]
    ring
  · simp only [ite_true]
    apply (e.sub ((poly_der p j q a v z).const_mul (Split.srcCoef p q true/2))).congr_deriv
    simp [BoundaryFlat.vertex,Split.coefficient,polynomial,move]
    ring

lemma trace_eq {F : ℂ → ℂ} (hw : w.a ≤ w.b) (d : Differentiable ℂ F) :
    trace g a F = prim F (g.z a w.b) - prim F (g.z a w.a) := by
  have u : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => prim F (g.z a x))
    (fun t ht => ((LogPlane.primitive d _).comp t (g.der a t (u ht))).congr_deriv
      (mul_comm _ _)) (g.regular a d u)

include hj hv in
theorem reduce (hw : w.a≤w.b) :
    trace g a (vertex g p j q y a v) = pinch (Δ v)
      (Split.coefficient p q y v*trace g a (polynomial p j q a v) +
        (surface g p j q y a v (g.z a w.b)-surface g p j q y a v (g.z a w.a))) := by
  have d : Differentiable ℂ (vertex g p j q y a v) :=
    ((((show Differentiable ℂ volumeZ from fun z => (vol_der z).differentiableAt).mul
      (differential v)).mul (show Differentiable ℂ (slope a j) from
       fun z => (slope_der a j z).differentiableAt)).mul (mixed_diff g p q y a)).neg
  have l : Differentiable ℂ (polynomial p j q a v) := fun z => (poly_der p j q a v z).differentiableAt
  have r := surface_der g p q y a hj hv
  have f : Differentiable ℂ (surface g p j q y a v) := fun z => (r z).differentiableAt
  have u : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  have eq : -(2*Δ v)*trace g a (vertex g p j q y a v) -
      Split.coefficient p q y v*trace g a (polynomial p j q a v) =
      surface g p j q y a v (g.z a w.b)-surface g p j q y a v (g.z a w.a) := by
    have i := (g.regular a d u).const_mul (-(2*Δ v))
    have j' := (g.regular a l u).const_mul (Split.coefficient p q y v)
    unfold trace
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub i j']
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => surface g p j q y a v (g.z a x))
      _ (i.sub j')
    intro x hx
    apply ((r _).comp x (g.der a x (u hx))).congr_deriv
    ring
  rw [←eq,pinch]
  have hn : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  field_simp
  ring

end MWZ.BoundaryFlat
