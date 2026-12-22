module
public import MWZ.ReturnRate
/-! Lower endpoint of the full mixed wave. Sum the two final primitives before bounding them. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


variable (p : Model) (j : Vec) (a b u : Bool) (w : Cutoffs) (θ : ℝ)

def pointA := (Sector.ray w θ).z a w.a

def moment := prim (reverseKernel p j a b u) (pointA b w θ)

def amount :=
  pair p j a u w.b - (moment p j a true u w θ + moment p j a false u w θ)

def total := amount p j a false w θ + amount p j a true w θ

theorem start_wave :
    let z := pointA a w θ
    let G := wave (Sector.ray w θ) p j 0 a
    G z = Ray.good a (mag j) p.m z * total p j a w θ ∧
      deriv G z = deriv (Ray.good a (mag j) p.m) z * total p j a w θ := by
  intro z G
  let g := Sector.ray w θ
  let f (b u : Bool) := child g p j 0 a b u
  let D (b u : Bool) := prim (reverseKernel p j a b u) (LogPlane.edge w.b) -
    moment p j a b u w θ
  have e (b : Bool) : g.z b w.b = LogPlane.edge w.b := by simp [g,Sector.ray,w.hb.ne]
  have c (b u : Bool) : f b u z = Ray.good a (mag j) p.m z * D b u := by
    unfold f child D moment pointA
    rw [← e b]
    change _ = _ * (_ - prim _ (g.z b w.a))
    change child g p j 0 a b u (g.z a w.a) = Ray.good a (mag j) p.m (g.z a w.a) * _
    unfold reverseKernel
    cases a <;> cases b <;> simp only [child,answer,part,QFT.InIn.propagator,Ray.bad,Ray.good,
      Bool.false_eq_true,ite_false,ite_true] <;> ring
  have r (b u : Bool) : deriv (f b u) z = deriv (Ray.good a (mag j) p.m) z * D b u := by
    unfold D
    rw [← e b]
    exact early g a b (mag j) p.m (LogPlane.mix p b 0 false j u).diff
  have m (u : Bool) := ((child_diff g p j 0 a true u z).hasDerivAt.add
    (child_diff g p j 0 a false u z).hasDerivAt)
  have dv : deriv G z = (deriv (f true false) z + deriv (f false false) z) +
        (deriv (f true true) z + deriv (f false true) z) := ((m false).add (m true)).deriv
  have d (u : Bool) : amount p j a u w θ = D true u + D false u := by
    unfold D amount pair
    ring
  rw [dv,total,d,d,r,r,r,r]
  change (f true false z + f false false z) + (f true true z + f false true z) = _ ∧ _
  rw [c,c,c,c]
  constructor <;> ring

theorem point_eq : pointA a w θ = Ray.onRay a (Real.log (T w)) (Y θ w) := by
  cases a <;> simp [pointA,T,Y,Sector.ray,LogPlane.edge,dir,Ray.onRay,Ray.point] <;> ring
end MWZ.Return
