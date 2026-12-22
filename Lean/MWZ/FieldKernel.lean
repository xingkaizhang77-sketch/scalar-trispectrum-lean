module
public import MWZ.FieldPrimitive
/-! Recombine both driven mixed propagators with the branch index still
open. The phase-stripped original field has only the derivative source. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

lemma mass {v : ℝ} (hv : v^2=p.m^2) :
    Δ v*(3-Δ v) = (p.m:ℂ)^2+9/4 := by
  unfold Δ
  have e : (v:ℂ)^2=(p.m:ℂ)^2 := by exact_mod_cast hv
  linear_combination -(phase_sq v) + e

variable {j : Vec} (hj : 0<mag j) (w : Cutoffs) (b : Bool)
def both {v : ℝ} (hv : v^2=p.m^2) :
    Sol (Dyson.leg (mag j) b).k (Δ v) (rhsMix p (Dyson.leg (mag j) b)) where
  f := (hard w p hj false false b).f + (hard w p hj false true b).f
  v := (hard w p hj false false b).v + (hard w p hj false true b).v
  first x hx := ((hard w p hj false false b).first x hx).add ((hard w p hj false true b).first x hx)
  second x hx := by
    apply (((hard w p hj false false b).second x hx).add
      ((hard w p hj false true b).second x hx)).congr_deriv
    have e : (Dyson.leg (mag j) b).k = mag j := rfl
    have hX : X p x = Bulk.power (-ix p.l) x := rfl
    rw [rhsMix,hX,← drive_eq]
    simp only [potential,e,mass p hv,mass p (rfl : p.m^2=p.m^2),Pi.add_apply]
    ring
  cf := by
    have f : rhsMix p (Dyson.leg (mag j) b) =
        Split.source p (mag j) false false b + Split.source p (mag j) false true b := by
      funext x
      exact (drive_eq p _ b x).symm
    rw [f]
    exact (regular p _ _ _ _).add (regular p _ _ _ _)

lemma shifted_eq (z : ℂ) (hz : z*(3-z)=(p.m:ℂ)^2+9/4)
    (W X K r G D : ℂ) :
    (p.Λ:ℂ)*(drive p X K r+3*D-(W+z*(3-z))*G)-
      I*p.BG*X*((-ix p.l)*(r-ix p.l*K)+3*r-W*K-ix p.l*r) =
    -2*p.c*p.l*p.BG*X*r + 3*slope p X K r D -
      (W+z*(3-z))*shift p X K G := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [drive,shift,slope,← alpha_eq p z hz,ix]
  field_simp
  ring_nf
  simp only [show I^3 = -I by rw [pow_succ,I_sq];ring,I_sq]
  ring

def old (U : Leg) (G : Wave) : Wave :=
  fun x => shift p (X p x) (U.f x) (G x)
def oldDot (U : Leg) (V : Wave) : Wave :=
  fun x => slope p (X p x) (U.f x) (x*U.v x) (x*V x)

theorem equation {z : ℂ} (hz : z*(3-z)=(p.m:ℂ)^2+9/4)
    (U : Leg) (G : Sol U.k z (rhsMix p U)) {x : ℝ} (hx : x<0) :
    HasDerivAt (old p U G.f) (oldDot p U G.v x / x) x ∧
    HasDerivAt (oldDot p U G.v)
      ((-2*p.c*p.l*p.BG*X p x*(x*U.v x) + 3*oldDot p U G.v x -
        potential U.k z x*old p U G.f x) / x) x := by
  have n := ofReal_ne_zero.mpr hx.ne
  have q : HasDerivAt (X p) (-ix p.l*X p x/x) x := power_deriv _ _ hx
  have d := q.const_mul (I*p.BG)
  constructor
  · apply (((G.first _ hx).const_mul (p.Λ:ℂ)).sub (d.mul (U.free.d x hx))).congr_deriv
    simp only [oldDot,slope]
    field_simp
    ring
  · have V := (dreal x).mul (G.second _ hx)
    have A := ((dreal x).mul (U.free.dd _ hx)).sub ((U.free.d _ hx).const_mul (ix p.l))
    apply ((V.const_mul (p.Λ:ℂ)).sub (d.mul A)).congr_deriv
    simp only [old,oldDot,potential,Pi.mul_apply,Pi.sub_apply,rhsMix]
    rw [← shifted_eq p z hz]
    field_simp
    ring
end MWZ.Fields
