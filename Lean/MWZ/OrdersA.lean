module
public import MWZ.OrdersMixedA
public import MWZ.OrdersDiff

/-! The selected 98 original terms, with the same finite ordered correction
and its boundary. The projections of the two arms are performed separately.
The expression is defined before either cutoff has been removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.A
open MWZ.Spectrum MWZ.General MWZ.Window MWZ.Window.Split MWZ.External MWZ.FiniteCollapsed
set_option maxHeartbeats 1300000
variable {p : Model} {K : Mom} {s : ℝ}

lemma tensor_eval (L R : ℝ → ℝ × ℝ → Data) (l r : Data) (f : Bool)
    (h : ∀ b a, Proven (fun e x => L e x b a) (l b a))
    (g : ∀ b a, Proven (fun e x => R e x b a) (r b a)) :
    Proven (fun e x => tensor (L e x) (R e x) f) (tensor l r f) := by
  cases f <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact ((h _ _).mul ((g _ _).add (g _ _))).add ((h _ _).mul ((g _ _).add (g _ _)))
  · exact (((h _ _).add (h _ _)).mul (g _ _)).add (((h _ _).add (h _ _)).mul (g _ _))

lemma atEnds_eval (s : ℝ) (h : Hard p (K 0) (K 1)) (g : Hard p (K 2) (K 3)) :
    Proven (fun e w => Protocol.two (independent e w) p K s) (rect p K s) := by
  let F (i j : Vec) (q : Bool) (e : ℝ) (x : ℝ × ℝ) :=
    weighted s p.m (Protocol.hard (independent e x) p i j q)
  have t {i j : Vec} (k : Hard p i j) (q b a : Bool) :
      Proven (fun e x => F i j q e x b a) (weighted s p.m (side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact (((k q a true)).scale _).add (((k q a false)).scale _)
  have y (q : Bool) := tensor_eval (F (K 0) (K 1) q) (F (K 2) (K 3) (!q)) _ _
    (flipAt K) (t h q) (t g (!q))
  unfold Protocol.two General.rect General.combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)


def fromTree (p : Model) (K : Mom) (s : ℝ) : Field :=
  fun e W => Tilt.sampled (fun w =>
    original w p K e - (reference w p K s e - reference w p K s 0) -
      (GeneralOrder.wedge w p (Order.sortedMom K) - GeneralOrder.boundary w p (Order.sortedMom K)) +
      (Protocol.two (independent e W) p K s - cut w p K s)) W

structure Inspection (p : Model) (K : Mom) (s : ℝ) : Prop where
  fixed : General.Fixed p K s
  recovery : Recovery p K s
  protocol : Protocol.Same p K s
  arms : Arm p (K 0) (K 1) ∧ Arm p (K 1) (K 0) ∧ Arm p (K 2) (K 3) ∧ Arm p (K 3) (K 2)
  left : Hard p (K 0) (K 1)
  right : Hard p (K 2) (K 3)
  diff : Proven (GeneralDiff.difference p K s) (GeneralDiff.value p K s)
  restore : Proven (fun e w => Protocol.two (independent e w) p K s) (rect p K s)
  tree : Proven (fromTree p K s) (read p K s)
  linked : Twice pos0 pos0 (fun e r => fromTree p K s e (diagonal r)) (read p K s)

theorem all {k l : ℝ} {P : Bool → Wave} {X : ℝ → Mom}
    (hp : Physical p P) (ha : p.α ≠ 0)
    (hk : 0<k) (hl : 0<l) (path : Path k l X) (v : Result p k l X) :
    ∀ᶠ s in pos0, Inspection p (X s) s := by
  obtain ⟨m,M,hd,hD,cfg⟩ := path.band hk hl
  obtain ⟨a,b,c,d⟩ := path.arms
  filter_upwards [recovery hk hl path v, Protocol.path hk hl path v,v.orderedEnds,
    GeneralDiff.ordered p hd hD X cfg, path_arm hp ha hk a b, path_arm hp ha hk b a,
    path_arm hp ha hl c d, path_arm hp ha hl d c, a.eventually (lt_mem_nhds hk),
    b.eventually (lt_mem_nhds hk), c.eventually (lt_mem_nhds hl), d.eventually (lt_mem_nhds hl)]
      with s recov protocol fixed diff ab ba cd dc ai bi ci di
  have lft := hard ai bi ab ba
  have rht := hard ci di cd dc
  have r := atEnds_eval (K:=X s) s lft rht
  have t : Proven (fromTree p (X s) s) (read p (X s) s) := by
    apply (diff.add r).congr
    intro e _ T b ht _ hb
    have hn : T < 0 := by linarith
    simp only [fromTree, GeneralDiff.difference, Tilt.sampled, hn,hb,and_self,dite_eq_left]
    rw [recov.full,recov.split]
    unfold rest
    abel
  exact ⟨fixed,recov,protocol,⟨ab,ba,cd,dc⟩,lft,rht,diff,r,t,t.linked⟩

end MWZ.Orders.A
