module
public import MWZ.JetPower
/-! Moving the initial point of the contour changes the closing
Wronskian by exactly two free solutions. No exchange of limits. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q b : Bool) {v a t : ℝ}

open SoftRetarded
lemma displacement {k m : ℝ} {D F U V : Wave}
    (P : Sol k (Δ m) D) (hu : Free k (Δ m) U V) (hf : Bulk.Reg F)
    (hm : m ≠ 0) (hq : quad (F-D)) (ha : a < 0) (ht : t < 0) :
    coeff P a t U V F - coeff P (-1) t U V F =
      coeff P a 0 U V F - coeff P (-1) 0 U V F := by
  have d := hf.sub P.cf
  have e (x : ℝ) (hx : x < 0) : (∫ y in x..0, density U (F-D) y) =
      (∫ y in x..t, density U (F-D) y) + ∫ y in t..0, density U (F-D) y :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((density_cont hu d).mono (negInterval hx ht)).intervalIntegrable
      (density_int hu hm d hq ht)).symm
  unfold SoftRetarded.coeff
  rw [e a ha,e (-1) (by norm_num)]
  abel

def form (k : ℝ) (v : ℝ) (U V : Wave) : Wave :=
  let L := Dyson.leg k false
  flux (Δ v) (Bulk.power (Δ v)) L.f L.v U V

lemma expand (y : Bool) (ha : a < 0) (v : ℝ) (ht : t < 0) :
    let H := vacuumAt p hj
    let k := mag j
    let P := Flux.field p q y k
    let F := Split.source p k q y
    Flux.movingEnd p hj q y a ha false v t - Flux.sub p k q y false v t =
      form k v H.u H.du t * coeff P a t H.v H.dv (F true) -
      form k v H.v H.dv t * coeff P a t H.u H.du (F false) := by
  intro H k P F
  let U := Dyson.leg k false
  let w := restrictTo a t ha ht
  have u := glue (w.window 0 p.m) H.kernel _ _
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  have E : (hard w p hj q y false).f t =
      junction H.kernel (F true) (F false) a H.kernel.u H.kernel.v t :=
    u.2.1.trans u.1
  have D : (hard w p hj q y false).v t =
      junction H.kernel (F true) (F false) a H.kernel.du H.kernel.dv t :=
    u.2.2.2.trans u.2.2.1
  refine Eq.trans ?_ (Flux.split (f:=U.f) (df:=U.v) P H.kernel ha
    (regular p k q y true) (regular p k q y false) v t ht)
  rw [Flux.movingEnd,dite_eq_left ht]
  simp only [localEdge,Split.boundary,Flux.sub,Flux.observed,flux,← show w = restrictTo a t ha ht from rfl,E,D]
  dsimp only [U,k,H,P,F,vacuumAt]
  ring

def change (k : ℝ) (q b y : Bool) (U V : Wave) (a : ℝ) :=
  Flux.coeffAt p k q b y U V a - Flux.coeffAt p k q b y U V (-1)

lemma delta (y : Bool) (ha : a < 0) (v : ℝ) (ht : t < 0) :
    let H := vacuumAt p hj
    let k := mag j
    Flux.movingEnd p hj q y a ha false v t -
      Flux.movingEnd p hj q y (-1) (by norm_num) false v t =
      form k v H.u H.du t * change p k q true y H.v H.dv a -
      form k v H.v H.dv t * change p k q false y H.u H.du a := by
  intro H k
  have e := expand p hj q y ha v ht
  have f := expand p hj q y (by norm_num : (-1:ℝ)<0) v ht
  have m := (Action.mu_pos p.principal).ne'
  simp only [change,Flux.coeffAt,
    ← displacement (Flux.field p q y k) H.negative (regular p k q y true) m
      (Flux.quad_source p q y k true) ha ht,
    ← displacement (Flux.field p q y k) H.free (regular p k q y false) m
      (Flux.quad_source p q y k false) ha ht]
  linear_combination e - f
end MWZ.Surface
