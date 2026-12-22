module
public import MWZ.BDOrderARel
public import MWZ.OrdersA

/-! Combining the equal-length arm with the direct unequal-momentum
correction and the two ordered mixed placements.  The reference arm
can be evaluated before or after Green reduction. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.General (side mixDifference)
open MWZ.Window.Split
set_option maxHeartbeats 1000000

abbrev Ref := Model → Vec → Bool → Bool → ℝ → Orders.Field

def sideWith (f : Ref) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  General.average2 (f p j q a v θ w) (f p i q a v θ w) +
    (direct p i j q a v θ w -
      General.average2 (direct p (-j) j q a v θ w) (direct p (-i) i q a v θ w)) +
    moved p i j q a v θ w + moved p j i q a v θ w

def withRef (f : Ref) (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  General.combine p K s (fun q a v => sideWith f p (K 0) (K 1) q a v θ w)
    (fun q a v => sideWith f p (K 2) (K 3) q a v θ w)

def solved (f : Ref) (p : Model) (j : Vec) :=
  ∀ q a u, BD (f p j q a (index p.m u)) (Moving.out p j q a (index p.m u))

variable {p : Model} {i j : Vec} {P : Bool → Wave}
  {X Y : Orders.Field} {x y : ℂ}

lemma post (p : Model) (hj : 0<mag j) : solved flat p j :=
  fun q a u => (flat_rel p hj q a _).proven (Orders.flat p hj q a (index p.m u)).result

lemma binBD (i : BD X x) (j : BD Y y) (f : ℂ → ℂ → ℂ)
    (c : Continuous (fun z : ℂ × ℂ => f z.1 z.2)) :
    BD (fun θ w => f (X θ w) (Y θ w)) (f x y) := by
  filter_upwards [i,j] with θ u v
  obtain ⟨_,b,d⟩ := u
  obtain ⟨_,g,h⟩ := v
  refine ⟨_,c.continuousAt.tendsto.comp (b.prodMk_nhds g),?_⟩
  filter_upwards [d,h] with t r s using c.continuousAt.tendsto.comp (r.prodMk_nhds s)

lemma addBD (i : BD X x) (j : BD Y y) :
    BD (fun θ w => X θ w + Y θ w) (x+y) := binBD i j (·+·) (by fun_prop)

lemma subBD (i : BD X x) (j : BD Y y) :
    BD (fun θ w => X θ w - Y θ w) (x-y) := binBD i j (·-·) (by fun_prop)

lemma mulBD (i : BD X x) (j : BD Y y) :
    BD (fun θ w => X θ w * Y θ w) (x*y) := binBD i j (·*·) (by fun_prop)

lemma scaleBD (i : BD X x) (c : ℂ) :
    BD (fun θ w => c * X θ w) (c*x) :=
  mulBD (X:=fun _ _ => c) (.of_forall fun _ =>
    ⟨fun _ => c,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩) i

variable {f : Ref} {K : Mom} {s : ℝ}

def SolvedArm (f : Ref) (p : Model) (i j : Vec) :=
  ∀ q a u, BD (sideWith f p i j q a (index p.m u)) (side p i j q a (index p.m u))

theorem solveSide (hp : External.Physical p P) (ha : p.α ≠ 0)
    (hi : 0<mag i) (hj : 0<mag j) (g : Orders.A.Arm p i j) (d : Orders.A.Arm p j i)
    (ei : solved f p i) (ej : solved f p j) : SolvedArm f p i j := by
  intro q a u
  let v := index p.m u
  obtain ⟨_,_,X,x,x'⟩ := g q a u
  obtain ⟨_,_,Y,y,y'⟩ := d q a u
  have h1 := scaleBD (addBD (ej q a u) (ei q a u)) (1/2)
  have dr {i j : Vec} (t : 0<mag i) (w : 0<mag j) :=
    (direct_rel p t w q a v).proven (Orders.directA p t w q a v)
  have h2 := subBD (dr hi hj) (scaleBD (addBD (dr (by rwa [mag_flip] : 0<mag (-j)) hj)
    (dr (by rwa [mag_flip] : 0<mag (-i)) hi)) (1/2))
  have z {j : Vec} (b : 0<mag j) :=
    (MWZ.Local.read_fp p (-j) j q b (mag_flip _) (neg_add_cancel _) a u).2
  have t1 := ((z hj).add (z hi)).scale (1/2)
  have t2 := (General.projected_direct p hi hj q a v).add ((((General.projected_direct p
    (by rwa [mag_flip] : 0<mag (-j)) hj q a v).add (General.projected_direct p
    (by rwa [mag_flip] : 0<mag (-i)) hi q a v)).scale (1/2)).scale (-1))
  simp only [neg_one_mul,←sub_eq_add_neg] at t2
  have t3 : Evaluates (fun e _ => mixDifference p i j q a v e) X :=
    ⟨_,fun _ _ => tendsto_const_nhds,x'⟩
  have t4 : Evaluates (fun e _ => mixDifference p j i q a v e) Y :=
    ⟨_,fun _ _ => tendsto_const_nhds,y'⟩
  change BD _ (SK.abel (General.response p i j q a v))
  rw [show SK.abel (General.response p i j q a v) = _ from SK.abel_eq (((t1.add t2).add t3).add t4)]
  exact addBD (addBD (addBD h1 h2) ((moved_rel hi hj q a v hp ha).proven x))
    ((moved_rel hj hi q a v hp ha).proven y)

lemma tensorBD (L R : ℝ → ℝ × ℝ → Data) (l r : Data) (b : Bool)
    (i : ∀ q a, BD (fun θ w => L θ w q a) (l q a))
    (j : ∀ q a, BD (fun θ w => R θ w q a) (r q a)) :
    BD (fun θ w => tensor (L θ w) (R θ w) b) (tensor l r b) := by
  cases b <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact addBD (mulBD (i _ _) (addBD (j _ _) (j _ _))) (mulBD (i _ _) (addBD (j _ _) (j _ _)))
  · exact addBD (mulBD (addBD (i _ _) (i _ _)) (j _ _)) (mulBD (addBD (i _ _) (i _ _)) (j _ _))

theorem solvePair (hp : External.Physical p P) (ha : p.α ≠ 0)
    (cfg : legal K) (e : Orders.A.Inspection p K s)
    (h : ∀ n : ℕ, n < 4 → solved f p (K n)) : BD (withRef f p K s) (General.rect p K s) := by
  obtain ⟨a,b,c,d⟩ := e.arms
  have left := solveSide hp ha (cfg 0 (by decide)) (cfg 1 (by decide)) a b (h 0 (by decide)) (h 1 (by decide))
  have right := solveSide hp ha (cfg 2 (by decide)) (cfg 3 (by decide)) c d (h 2 (by decide)) (h 3 (by decide))
  let F (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => sideWith f p i j q a v θ w)
  have t {i j : Vec} (k : SolvedArm f p i j) (q b a : Bool) :
      BD (fun θ w => F i j q θ w b a) (Split.weighted s p.m (side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact addBD (scaleBD (k q a true) _) (scaleBD (k q a false) _)
  have y (q : Bool) := tensorBD (F (K 0) (K 1) q) (F (K 2) (K 3) (!q)) _ _
    (Split.flipAt K) (t left q) (t right (!q))
  unfold withRef General.rect General.combine
  simp only [Fintype.sum_bool]
  exact addBD (y true) (y false)

theorem solve (hp : External.Physical p P) (ha : p.α ≠ 0)
    (cfg : legal K) (e : Orders.A.Inspection p K s) : BD (pair p K s) (General.rect p K s) :=
  solvePair hp ha cfg e fun n t => post p (cfg n t)

end MWZ.BDOrderA.Native
