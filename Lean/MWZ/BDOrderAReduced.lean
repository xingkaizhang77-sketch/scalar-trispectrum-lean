module
public import MWZ.BDOrderANested
/-! Comparison on every fixed closing surface for the Green-reduced
add-back. Equality of late limits is derived separately from coincidence
of both regularizations at that surface. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Window.Split
open MWZ.General (side mixDifference)
set_option maxHeartbeats 1300000

variable {i j : Vec} {p : Model} {K : Mom} {s : ℝ} {P : Bool → Wave}

def realSide (f : Ref) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun e w =>
  General.average2 (f p j q a v e w) (f p i q a v e w) +
    (realDirect p i j q a v e w -
      General.average2 (realDirect p (-j) j q a v e w) (realDirect p (-i) i q a v e w)) +
    Orders.A.moved p i j q a v e w + Orders.A.moved p j i q a v e w

def realWith (f : Ref) (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun e w =>
  General.combine p K s (fun q a v => realSide f p (K 0) (K 1) q a v e w)
    (fun q a v => realSide f p (K 2) (K 3) q a v e w)

def realPair := realWith realFlat

def realBefore : Ref := fun p j q a v =>
  Orders.mean (fun w => MWZ.Local.fp p (-j) j q w a v)

theorem realBefore_eq (p : Model) (K : Mom) (s : ℝ) : realWith realBefore p K s =
    (fun e w => General.Protocol.two (Orders.A.independent e w) p K s) := rfl

variable {f g : Ref}
def SolvedReal (p : Model) (i j : Vec) :=
  ∀ q a u, Orders.Proven (realSide realFlat p i j q a (index p.m u)) (side p i j q a (index p.m u))

theorem real_side (hi : 0<mag i) (hj : 0<mag j) (g : Orders.A.Arm p i j)
    (d : Orders.A.Arm p j i) : SolvedReal p i j := by
  intro q a u
  let v := index p.m u
  obtain ⟨_,_,X,x,x'⟩ := g q a u
  obtain ⟨_,_,Y,y,y'⟩ := d q a u
  have h1 := (((Orders.flat p hj q a v).result.add (Orders.flat p hi q a v).result).scale (1/2))
  have h2 := (Orders.directA p hi hj q a v).sub
    (((Orders.directA p (by rwa [mag_flip] : 0<mag (-j)) hj q a v).add
      (Orders.directA p (by rwa [mag_flip] : 0<mag (-i)) hi q a v)).scale (1/2))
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
  change Orders.Proven _ (SK.abel (General.response p i j q a v))
  rw [show SK.abel (General.response p i j q a v) = _ from SK.abel_eq (((t1.add t2).add t3).add t4)]
  exact (((h1.add h2).add x).add y)

theorem provenReduced (cfg : legal K) (e : Orders.A.Inspection p K s) :
    Orders.Proven (realPair p K s) (General.rect p K s) := by
  obtain ⟨a,b,c,d⟩ := e.arms
  have left := real_side (cfg 0 (by decide)) (cfg 1 (by decide)) a b
  have right := real_side (cfg 2 (by decide)) (cfg 3 (by decide)) c d
  let F (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => realSide realFlat p i j q a v θ w)
  have t {i j : Vec} (k : SolvedReal p i j) (q b a : Bool) :
      Orders.Proven (fun θ w => F i j q θ w b a) (Split.weighted s p.m (side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact ((k q a true).scale _).add ((k q a false).scale _)
  have y (q : Bool) := Orders.A.tensor_eval (F (K 0) (K 1) q) (F (K 2) (K 3) (!q)) _ _
    (Split.flipAt K) (t left q) (t right (!q))
  unfold realPair realWith General.rect General.combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)

def linked (f g : Ref) (p : Model) (j : Vec) :=
  ∀ q a u, Rel (f p j q a (index p.m u)) (g p j q a (index p.m u))

def linkedSide (f g : Ref) (p : Model) (i j : Vec) :=
  ∀ q a u, Rel (realSide f p i j q a (index p.m u)) (sideWith g p i j q a (index p.m u))

lemma linkSide (hp : External.Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (hj : 0<mag j)
    (a : linked f g p i) (b : linked f g p j) : linkedSide f g p i j := by
  intro q t u
  let v := index p.m u
  have d := minus (direct_rel p hi hj q t v)
    (mean2 (direct_rel p (by rwa [mag_flip] : 0<mag (-j)) hj q t v)
      (direct_rel p (by rwa [mag_flip] : 0<mag (-i)) hi q t v))
  exact plus (plus (plus (mean2 (b q t u) (a q t u)) d) (moved_rel hi hj q t v hp ha))
    (moved_rel hj hi q t v hp ha)

lemma tensorRel (L R M N : ℝ → ℝ × ℝ → Data) (b : Bool)
    (i : ∀ q a, Rel (fun θ w => L θ w q a) (fun θ w => M θ w q a))
    (j : ∀ q a, Rel (fun θ w => R θ w q a) (fun θ w => N θ w q a)) :
    Rel (fun θ w => tensor (L θ w) (R θ w) b) (fun θ w => tensor (M θ w) (N θ w) b) := by
  cases b <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact plus (times (i _ _) (plus (j _ _) (j _ _))) (times (i _ _) (plus (j _ _) (j _ _)))
  · exact plus (times (plus (i _ _) (i _ _)) (j _ _)) (times (plus (i _ _) (i _ _)) (j _ _))

theorem relWith (hp : External.Physical p P) (ha : p.α ≠ 0)
    (cfg : legal K) (h : ∀ n : ℕ, n<4 → linked f g p (K n)) :
    Rel (realWith f p K s) (withRef g p K s) := by
  have left := linkSide hp ha (cfg 0 (by decide)) (cfg 1 (by decide)) (h 0 (by decide)) (h 1 (by decide))
  have right := linkSide hp ha (cfg 2 (by decide)) (cfg 3 (by decide)) (h 2 (by decide)) (h 3 (by decide))
  let F (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => realSide f p i j q a v θ w)
  let G (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => sideWith g p i j q a v θ w)
  have t {i j : Vec} (k : linkedSide f g p i j) (q b a : Bool) :
      Rel (fun θ w => F i j q θ w b a) (fun θ w => G i j q θ w b a) := by
    simp only [F,G,Split.weighted,Fintype.sum_bool]
    exact plus (scale (k q a true) _) (scale (k q a false) _)
  have y (q : Bool) := tensorRel (F (K 0) (K 1) q) (F (K 2) (K 3) (!q))
    (G (K 0) (K 1) q) (G (K 2) (K 3) (!q)) (Split.flipAt K) (t left q) (t right (!q))
  unfold realWith withRef General.combine
  simp only [Fintype.sum_bool]
  exact plus (y true) (y false)

theorem relReduced (hp : External.Physical p P) (ha : p.α ≠ 0)
    (cfg : legal K) : Rel (realPair p K s) (pair p K s) :=
  relWith hp ha cfg (fun n t q a u => flat_rel p (cfg n t) q a (index p.m u))

end MWZ.BDOrderA.Native
