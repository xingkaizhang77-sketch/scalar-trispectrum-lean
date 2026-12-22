module
public import MWZ.OrdersShared

open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.Four
open MWZ MWZ.Local MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed
def Side (X : Cutoffs → Block) (A : Block) (m : ℝ) :=
  ∀ a u : Bool, Stable (fun w => X w a (index m u)) (A a (index m u))

lemma side (p : Model) {i j : Vec} (hj : 0<mag j) (hz : i+j=0) (q : Bool) :
    Side (MWZ.Local.fp p i j q) (out p j q) p.m := by
  rw [eq_neg_of_add_eq_zero_left hz]
  exact fun a u => equalArm p hj q a u

lemma col_s {X : Cutoffs → Block} {A : Block} {m : ℝ} (h : Side X A m)
    (u b a : Bool) :
    Stable (fun w => column 1 m u (X w) b a) (column 1 m u A b a) :=
  (h a u).scale _

lemma join (p : Model) {i j : Vec} (hj : 0<mag j) (hz : i+j=0) (q u : Bool) :
    Stable (part p i j q u) (sumAt (index p.m u) (out p j q)) := by
  have g := side p hj hz q
  apply ((g true u).add (g false u)).congr
  intro w _
  simp only [part,sumAt,MWZ.Local.fp,Local.edge,Pi.add_apply,localCT,Moving.phase,MWZ.sign,ite_true,
    Bool.false_eq_true,ite_false,common]
  ring

lemma crossed_joint {X Y : Cutoffs → Block} {A B : Block} {m : ℝ} (h : Side X A m)
    (k : Side Y B m) (f : Bool) :
    Coupled (fun l r => products m (X l) (Y r) f) (products m A B f) := by
  have c (u : Bool) :
      Coupled (fun l r => tensor (column 1 m u (X l)) (column 1 m (!u) (Y r)) f)
        (tensor (column 1 m u A) (column 1 m (!u) B) f) := by
    cases f
    · have t (b : Bool) := coupled_mul (col_s h u b (!b))
        ((col_s k (!u) (!b) true).add (col_s k (!u) (!b) false))
      simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
      exact (t true).add (t false)
    · have t (b : Bool) := coupled_mul ((col_s h u b true).add (col_s h u b false))
        (col_s k (!u) (!b) b)
      simp only [tensor,ite_true,Fintype.sum_bool]
      exact (t true).add (t false)
  simp only [products,Fintype.sum_bool]
  exact (c true).add (c false)

variable (p : Model) (K : Mom)
theorem local_joint (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (h : mag (K 0) = mag (K 1)) (t : mag (K 2) = mag (K 3)) (z : K 0+K 1=0) (v : K 2+K 3=0)
    (ha : p.α ≠ 0) :
    Coupled (pairCut p K) (printedLocal p (mag (K 1)) (mag (K 3))) := by
  have e : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,h,t,show mag (K 3)+mag (K 3) < mag (K 1)+mag (K 1) ↔
      mag (K 3) < mag (K 1) by constructor <;> intro <;> linarith]
  have a (q : Bool) := crossed_joint (X := MWZ.Local.fp p (K 0) (K 1) q)
    (Y := MWZ.Local.fp p (K 2) (K 3) (!q)) (A := out p (K 1) q) (B := out p (K 3) (!q)) (m := p.m)
    (side p hj z q) (side p hl v (!q)) (flipAt K)
  rw [← identify p _ _ hj hl ha,← e]
  unfold pairCut
  simp only [selected,Fintype.sum_bool]
  exact (a true).add (a false)

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H
lemma phase_joint {s : ℝ} (hs : 0<s) (ha : p.α ≠ 0) :
    Coupled (Probe.diagonal p s (X 0)) (printed p s (X 0)) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have pair (u q : Bool) : Coupled (Probe.paired p s (X 0) u q)
      (joinedAt s p.m u (out p (X 0 1) q) (out p (X 0 3) (!q))) := by
    have e := coupled_mul ((join p j H.zero.1 q u).scale (amplitude s p.m u))
      (join p l H.zero.2 (!q) u)
    simp only [sumAt,mul_assoc] at e
    unfold Probe.paired joinedAt sumAt
    exact e
  rw [printed,← both p (X 0 1) (X 0 3) j l ha hs]
  unfold Probe.diagonal
  simp only [signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))

theorem simultaneous_signal (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    Coupled (Local.four p s (X 0)) (paper p (X 0 1) (X 0 3) s) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have c := local_joint p _ j l H.pairs.1 H.pairs.2 H.zero.1 H.zero.2 ha
  rw [sum_paper]
  exact c.add (phase_joint p H hs ha)


end MWZ.Orders.Four
