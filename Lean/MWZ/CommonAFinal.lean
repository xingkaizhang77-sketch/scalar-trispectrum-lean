module
public import MWZ.CommonAPair
/-! A single negative closing time throughout the original projected
tree, including both hard placements in the two arms. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.External MWZ.FiniteCollapsed MWZ.General
open MWZ.Orders (Twice Three Proven)
open MWZ.Orders.A (independent)
set_option maxHeartbeats 1000000
variable {p : Model} {P : Bool → Wave} {i j : Vec} {K : Mom} {s : ℝ}

lemma tensor_pair (L R L' R' : ℝ → ℝ × ℝ → Data) (l r : Data) (f : Bool)
    (h : ∀ b a, Pair (fun e x => L e x b a) (fun e x => L' e x b a) (l b a))
    (g : ∀ b a, Pair (fun e x => R e x b a) (fun e x => R' e x b a) (r b a)) :
    Pair (fun e x => tensor (L e x) (R e x) f) (fun e x => tensor (L' e x) (R' e x) f)
      (tensor l r f) := by
  cases f <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact ((h _ _).mul ((g _ _).add (g _ _))).add ((h _ _).mul ((g _ _).add (g _ _)))
  · exact (((h _ _).add (h _ _)).mul (g _ _)).add (((h _ _).add (h _ _)).mul (g _ _))

theorem restore (hp : Physical p P) (legal : LogPlane.legal K) (v : Orders.A.Inspection p K s) :
    Pair (fun e w => Protocol.two (independent e w) p K s)
      (fun e w => Protocol.two (shared e w) p K s) (rect p K s) := by
  let F (eval : ℝ → ℝ × ℝ → Protocol.Term → ℂ) (i j : Vec) (q : Bool) (e : ℝ) (x : ℝ × ℝ) :=
    weighted s p.m (Protocol.hard (eval e x) p i j q)
  have t {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (l : armOK p i j) (k : Orders.A.Hard p i j)
      (q b a : Bool) :
      Pair (fun e x => F independent i j q e x b a) (fun e x => F shared i j q e x b a)
        (weighted s p.m (side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact ((Pair.change (k q a true) (arm_change hp hi hj l q a true)).scale _).add
      ((Pair.change (k q a false) (arm_change hp hi hj l q a false)).scale _)
  have y (q : Bool) := tensor_pair (F independent (K 0) (K 1) q) (F independent (K 2) (K 3) (!q))
    (F shared (K 0) (K 1) q) (F shared (K 2) (K 3) (!q)) _ _ (flipAt K)
    (t (legal 0 (by decide)) (legal 1 (by decide)) v.fixed.left v.left q)
    (t (legal 2 (by decide)) (legal 3 (by decide)) v.fixed.right v.right (!q))
  unfold Protocol.two General.rect General.combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)

def fromTree (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun e W => Tilt.sampled (fun w =>
    original w p K e - (reference w p K s e - reference w p K s 0) -
      (GeneralOrder.wedge w p (Order.sortedMom K) - GeneralOrder.boundary w p (Order.sortedMom K)) +
      (Protocol.two (shared e W) p K s - General.cut w p K s)) W

theorem pair (hp : Physical p P) (legal : LogPlane.legal K) (v : Orders.A.Inspection p K s) :
    Pair (Orders.A.fromTree p K s) (fromTree p K s) (General.read p K s) := by
  apply ((Pair.same v.diff).add (restore hp legal v)).congr
  all_goals
    intro e T b hn hb
    simp only [Orders.A.fromTree,fromTree,GeneralDiff.difference,Tilt.sampled,
      hn,hb,and_self,dite_eq_left]
    rw [v.recovery.full,v.recovery.split]
    unfold rest
    abel

theorem read (hp : Physical p P) (legal : LogPlane.legal K) (v : Orders.A.Inspection p K s) :
    Three pos0 future atBot (fun e b T => fromTree p K s e (T,b)) (General.read p K s) :=
  (pair hp legal v).read

end MWZ.CommonA
