module
public import PhyslibAlpha.QFT.InIn.Evaluation
public import PhyslibAlpha.QFT.InIn.Exchange
public import PhyslibAlpha.QFT.Wightman
public import Mathlib.Algebra.BigOperators.Fin

/-! MWZ, equations (3.8), (3.35), (C.1). Fixed external routing, one labelled
vertex at each end of the exchanged line. This is an ordered pair of specified
insertions, after the two orderings have cancelled the Dyson factorial. -/
open QFT.Wick QFT.InIn Complex MeasureTheory
open scoped ComplexConjugate
namespace MWZ
@[expose] public section

/-- L and R label the two groups of external ξ momenta in a specified channel.
S and T denote opposite heavy charges. -/
inductive Field | L | R | S | T deriving DecidableEq
open MWZ.Field

def rule : PairingRule Field where
  allowSelf := false
  contracts
    | L, L | R, R | S, T | T, S => true
    | _, _ => false

inductive Route | collapsed | single | squeezed deriving DecidableEq
open Route
def ext : Route → List Field
  | collapsed => [L,L,R,R]
  | single => [L,L,L,R]
  | squeezed => [L,L,R]

def slots : Route → Fin 2 → List Field
  | collapsed => ![[L,L,S],[R,R,T]]
  | single => ![[L,L,L,S],[R,T]]
  | squeezed => ![[L,L,S],[R,T]]

def wires : Route → Graph Field 2
  | collapsed => [.boundary 0 0 L L, .boundary 1 0 L L, .boundary 2 1 R R,
      .boundary 3 1 R R, .bulk 0 1 S T]
  | single => [.boundary 0 0 L L, .boundary 1 0 L L, .boundary 2 0 L L,
      .boundary 3 1 R R, .bulk 0 1 S T]
  | squeezed => [.boundary 0 0 L L, .boundary 1 0 L L, .boundary 2 1 R R, .bulk 0 1 S T]

def count : Route → ℕ | collapsed => 4 | single => 6 | squeezed => 2

set_option maxHeartbeats 2000000 in
/-- All connected, loop-free pairings in each channel, including their multiplicities. -/
theorem trees (d : Route) :
    let w := word (ext d) (slots d)
    (rule.select 0 w).map (graph w) = List.replicate (count d) (wires d) := by
  cases d <;> decide +kernel

noncomputable section

abbrev Legs := ℕ → Bool → ℂ
def kernel (K : Legs) (D : Pair) : Kernel Field 2 where
  time := id
  boundary i _ _ _ := ⟨K i false, K i true⟩
  bulk _ _ _ _ _ _ _ _ := D

/-- Monomial coefficients include the factorials, but not the SK phases. -/
def tree (d : Route) (x y : ℝ) (a b : Bool) (V W : ℂ) (K : Legs) (D : Pair) :=
  (Expansion.bosonic rule).integrand 0 (ext d)
    (fun i => ⟨slots d i, fun _ _ => ![V,W] i⟩)
    (kernel K D) ![⟨a⟩,⟨b⟩] ![x,y]

def legs (K : Legs) (a b : Bool) : Route → ℂ
  | collapsed => K 0 a * K 1 a * K 2 b * K 3 b
  | single => K 0 a * K 1 a * K 2 a * K 3 b
  | squeezed => K 0 a * K 1 a * K 2 b

def line (x y : ℝ) (a b : Bool) (D : Pair) :=
  propagator (decide (y < x)) a b D.greater D.lesser

lemma evaluate (d : Route) (x y : ℝ) (a b : Bool) (V W : ℂ) (K : Legs) (D : Pair) :
    tree d x y a b V W K D = count d * (phase a * V) * (phase b * W) *
      line x y a b D * legs K a b d := by
  rw [tree, Expansion.unsigned_integrand]
  dsimp only
  rw [trees, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Fin.prod_univ_two]
  cases d <;> simp [Kernel.product, wires, List.mapIdx_cons, Kernel.edge, kernel,
    contourPropagator_boson, Pair.reverse, TimeOrder.ofTimes, TimeOrder.first,
    Branch.forward, Branch.phase, legs, line, count, show ∀ (b : Bool) (i : ℕ),
      propagator true true b (K i true) (K i false) = K i b from by intro b i; cases b <;> rfl] <;> ring
end
end
end MWZ
