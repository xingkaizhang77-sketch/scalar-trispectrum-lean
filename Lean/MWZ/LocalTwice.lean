module
public import MWZ.LocalEnds
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed

def Double (F : Cutoffs → Cutoffs → ℂ) (v : ℂ) :=
  Twice F v ∧ Twice (fun l r => F r l) v
lemma Double.add {F G : Cutoffs → Cutoffs → ℂ} {x y : ℂ} (h : Double F x) (t : Double G y) :
    Double (fun l r => F l r + G l r) (x+y) := ⟨h.1.add t.1,h.2.add t.2⟩

lemma both_orders {f g : Cutoffs → ℂ} {x y : ℂ} (a : Reads f x) (b : Reads g y) :
    Double (fun l r => f l * g r) (x*y) := by
  constructor
  · simpa only [one_mul] using product_read a b 1
  · simpa only [one_mul,mul_comm y x,mul_comm (g _) (f _)] using product_read b a 1

def SideReads (X : Cutoffs → Block) (A : Block) (m : ℝ) :=
  ∀ a u : Bool, Reads (fun w => X w a (index m u)) (A a (index m u))
lemma col {X : Cutoffs → Block} {A : Block} {m : ℝ} (h : SideReads X A m)
    (u b a : Bool) :
    Reads (fun w => column 1 m u (X w) b a) (column 1 m u A b a) :=
  (h a u).scale _

lemma both_products {X Y : Cutoffs → Block} {A B : Block} {m : ℝ} (h : SideReads X A m)
    (k : SideReads Y B m) (f : Bool) :
    Double (fun l r => products m (X l) (Y r) f) (products m A B f) := by
  have c (u : Bool) :
      Double (fun l r => tensor (column 1 m u (X l)) (column 1 m (!u) (Y r)) f)
        (tensor (column 1 m u A) (column 1 m (!u) B) f) := by
    cases f
    · have t (b : Bool) := both_orders (col h u b (!b))
        ((col k (!u) (!b) true).add (col k (!u) (!b) false))
      simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
      exact (t true).add (t false)
    · have t (b : Bool) := both_orders ((col h u b true).add (col h u b false))
        (col k (!u) (!b) b)
      simp only [tensor,ite_true,Fintype.sum_bool]
      exact (t true).add (t false)
  simp only [products,Fintype.sum_bool]
  exact (c true).add (c false)

variable (p : Model) (K : Mom)
theorem local_pair (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (h : mag (K 0) = mag (K 1)) (t : mag (K 2) = mag (K 3)) (z : K 0+K 1=0) (v : K 2+K 3=0)
    (ha : p.α ≠ 0) :
    Double (pairCut p K) (printedLocal p (mag (K 1)) (mag (K 3))) := by
  have e : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,h,t,show mag (K 3)+mag (K 3) < mag (K 1)+mag (K 1) ↔
      mag (K 3) < mag (K 1) by constructor <;> intro <;> linarith]
  have a (q : Bool) := both_products (X := fp p (K 0) (K 1) q)
    (Y := fp p (K 2) (K 3) (!q)) (A := out p (K 1) q) (B := out p (K 3) (!q)) (m := p.m)
    (read_fp p _ _ q hj h z) (read_fp p _ _ (!q) hl t v) (flipAt K)
  rw [← identify p _ _ hj hl ha,← e]
  unfold pairCut
  simp only [selected,Fintype.sum_bool]
  exact (a true).add (a false)
end MWZ.Local
