module
public import MWZ.OrdersPrimitive
import all Clock.Reading
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Moving MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

lemma polynom (E : InIn.End) (a : Bool) (r : ℝ) :
    Control (fun x => InIn.M (s E.w) (Moving.phase a * (2*r)) x *
      Ray.pol E (Moving.phase a) (2*(r:ℂ)*x)) := by
  let z := Moving.phase a * (2*r)
  let w := s E.w
  have h : z.re=0 := by simp [z,(Ray.direction (iphase a) 0).2.2.2.1]
  let u := E.u * (z/2)^2 + E.v*(r:ℂ)^2
  let v := E.v*(r:ℂ)^2*z
  let m := E.v*(r:ℂ)^2*((z/2)^2-(r:ℂ)^2)
  have b := (((Control.vertex E.w h).scale E.u).add
    ((Control.moment (z:=w+2) (by norm_num [w,Clock.s,ix]) h).scale u) |>.add
    ((Control.moment (z:=w+3) (by norm_num [w,Clock.s,ix]) h).scale v) |>.add
    ((Control.moment (z:=w+4) (by norm_num [w,Clock.s,ix]) h).scale m))
  apply b.congr
  intro t ht
  have p (n : ℕ) := General.m_shift w z (mem_Ioi.mp ht) n
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  norm_num only [Nat.cast_ofNat] at p2 p3 p4
  dsimp only
  rw [p2,p3,p4,InIn.vertex,Ray.pol]
  unfold u v m w z
  ring

variable (p : Model) {j : Vec} (hj : 0<mag j) (q a : Bool) (v : ℝ)
include hj in
lemma smooth_hard :
    Control (fun x => Moving.phase a * Split.scaled p (mag j) q a v (-x)) := by
  let E := Split.endpoint p q v
  let r := mag j
  refine ((polynom E a r).scale (Moving.phase a * extNorm r ^ 2)).congr ?_
  intro x hx
  have hn := neg_lt_zero.mpr (mem_Ioi.mp hx)
  have t := Ray.physical_density E (Split.freq p q) v rfl hj hn a
  rw [Ray.power_eq _ _ hn,Ray.current_eq] at t
  dsimp only [Split.scaled]
  rw [←t]
  simp only [InIn.M,ofReal_neg,neg_neg]
  simp only [r,E,Split.endpoint,Moving.phase]
  ring

def adjustedCT (p : Model) (j : Vec) (q a : Bool) (v x : ℝ) :=
  let E := Split.endpoint p q v
  Moving.phase a * E.u * (extNorm (mag j)^2 * ((x:ℂ)^s E.w/s E.w))

lemma total_flat (j : Vec) (w : Cutoffs) :
    total (fun x => Moving.phase a * Split.scaled p (mag j) q a v (-x))
      (adjustedCT p j q a v) w =
      flatPart w p (mag j) q a v + localCT p j q a v w := by
  rw [total,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (Split.scaled p (mag j) q a v),neg_neg,neg_neg]
  exact congrArg (· + localCT p j q a v w) (flatten w p _ _ _ _)

include hj in
lemma flat : Stable (fun w => flatPart w p (mag j) q a v + localCT p j q a v w)
    (Moving.out p j q a v) := by
  rw [show (fun w => flatPart w p (mag j) q a v + localCT p j q a v w) = _
    from (funext (total_flat p q a v j)).symm]
  apply weighted_stable (smooth_hard p hj q a v)
  · rw [funext (total_flat p q a v j)];exact read_flat p hj q a v
  intro e he
  let E := Split.endpoint p q v
  have k := (missing e E.w he).const_mul (Moving.phase a * E.u * extNorm (mag j)^2)
  rw [mul_zero] at k
  apply k.congr
  intro t
  dsimp only [adjustedCT,E]
  ring

include hj in
theorem equalArm (u : Bool) :
    Stable (fun w => MWZ.Local.fp p (-j) j q w a (index p.m u))
      (Moving.out p j q a (index p.m u)) := by
  let v := index p.m u
  have hv : v^2=p.m^2 := by cases u <;> simp [v,index]
  have e : mag (-j)=mag j := by simp [mag,scalar]
  have z : mag (-j+j)=0 := by simp [mag,scalar]
  have h := (flat p hj q a v).add (edge p hj q a hv e)
  rw [add_zero] at h
  apply h.congr
  intro w hw
  change rawAt w p (-j) j q a v + (localCT p j q a v w - common p (-j) j q a v w) = _
  rw [branch_exact w p hw hj e q a hv,physical_eq w p q a v hj e,
    finite_part w p hj q a v]
  simp only [Split.correction,z,ofReal_zero,zero_pow (by decide : 2≠0),zero_div,zero_mul,mul_zero,
    intervalIntegral.integral_zero]
  ring
end MWZ.Orders
