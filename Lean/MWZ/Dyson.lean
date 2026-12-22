module
public import MWZ.Integrals
public import MWZ.Action

/-! Sum over the two insertions in a fixed external momentum routing.
L, R label external groups, S, T label the two ends of the charged line. -/
open Complex QFT.Wick QFT.InIn MeasureTheory
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Dyson
open MWZ.Field Route

/-- The routed single-heavy words. Derivative insertions on a given leg
are evaluated separately with the corresponding differentiated kernel. -/
def fields : Fin 4 → List Field := ![[L,L,S],[R,R,T],[L,L,L,S],[R,T]]
def left : Route → Fin 4 | single => 2 | _ => 0
def right : Route → Fin 4 | collapsed => 1 | _ => 3

def backwards : Route → Graph Field 2
  | collapsed => [.boundary 0 1 L L, .boundary 1 1 L L, .boundary 2 0 R R,
      .boundary 3 0 R R, .bulk 0 1 T S]
  | single => [.boundary 0 1 L L, .boundary 1 1 L L, .boundary 2 1 L L,
      .boundary 3 0 R R, .bulk 0 1 T S]
  | squeezed => [.boundary 0 1 L L, .boundary 1 1 L L, .boundary 2 0 R R, .bulk 0 1 T S]

set_option maxHeartbeats 5000000 in
theorem select (d : Route) (i j : Fin 4) :
    let w := word (ext d) ![fields i, fields j]
    (rule.select 0 w).map (graph w) =
      if i = left d ∧ j = right d then List.replicate (count d) (wires d)
      else if i = right d ∧ j = left d then List.replicate (count d) (backwards d)
      else [] := by
  cases d <;> fin_cases i <;> fin_cases j <;> decide +kernel

abbrev Coeff := Fin 4 → ℝ → ℂ
def basis (C : Coeff) (i : Fin 4) : Vertex Field := ⟨fields i, fun _ => C i⟩
def propagators (K : ℝ → Legs) (h : ℝ → ℂ) : Kernel Field 2 where
  time := id
  boundary i _ _ x := ⟨K x i false, K x i true⟩
  bulk _ _ _ _ _ _ x y := heavy (h x) (h y)

def join (d : Route) (K : ℝ → Legs) (x y : ℝ) : Legs :=
  fun i => if i < (if d = single then 3 else 2) then K x i else K y i

lemma swap_line (h : ℝ → ℂ) (x y : ℝ) (a b : Bool) :
    line y x b a (heavy (h y) (h x)) = line x y a b (heavy (h x) (h y)) := by
  rw [heavy_eq, heavy_eq]
  rcases lt_trichotomy x y with e|e|e
  · cases a <;> cases b <;> simp [propagator, e, not_lt_of_ge e.le, mul_comm]
  · subst y; cases a <;> cases b <;> simp [propagator, mul_comm]
  · cases a <;> cases b <;> simp [propagator, e, not_lt_of_ge e.le, mul_comm]

def term (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ) (a b : Bool) (x y : ℝ) :=
  tree d x y a b (C (left d) x) (C (right d) y) (join d K x y) (heavy (h x) (h y))

private lemma product (d : Route) (K : ℝ → Legs) (h : ℝ → ℂ) (a b : Bool) (x y : ℝ) :
    (propagators K h).product (fun _ => false) (wires d) ![⟨a⟩,⟨b⟩] ![x,y] =
      line x y a b (heavy (h x) (h y)) * legs (join d K x y) a b d ∧
    (propagators K h).product (fun _ => false) (backwards d) ![⟨b⟩,⟨a⟩] ![y,x] =
      line y x b a (heavy (h y) (h x)) * legs (join d K x y) a b d := by
  cases d <;> constructor <;> simp [Kernel.product, wires, backwards, List.mapIdx_cons,
    Kernel.edge, propagators, contourPropagator_boson, Pair.reverse, TimeOrder.ofTimes,
    TimeOrder.first, Branch.forward, legs, join, line, show ∀ (b : Bool) (i : ℕ) (t : ℝ),
      propagator true true b (K t i true) (K t i false) = K t i b from by
        intro b i t; cases b <;> rfl] <;> ring

def entry (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ)
    (i j : Fin 4) (a b : Bool) (x y : ℝ) :=
  (Expansion.bosonic rule).integrand 0 (ext d) (basis C ∘ ![i,j])
    (propagators K h) ![⟨a⟩,⟨b⟩] ![x,y]

theorem entry_eq (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ)
    (i j : Fin 4) (a b : Bool) (x y : ℝ) :
    entry d C K h i j a b x y =
      if i = left d ∧ j = right d then term d C K h a b x y
      else if i = right d ∧ j = left d then term d C K h b a y x else 0 := by
  rw [entry, Expansion.unsigned_integrand]
  dsimp only
  have hw : (fun v => ((basis C ∘ ![i,j]) v).fields) = ![fields i, fields j] := by
    funext v; fin_cases v <;> rfl
  rw [hw, select, Fin.prod_univ_two]
  split_ifs with h₁ h₂
  · rcases h₁ with ⟨rfl,rfl⟩
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, (product d K h a b x y).1,
      term, evaluate]
    simp [basis, Branch.phase]; ring
  · rcases h₂ with ⟨rfl,rfl⟩
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, (product d K h b a y x).2,
      swap_line h y x b a, term, evaluate]
    simp [basis, Branch.phase]; ring
  · simp

private lemma sum_two {α : Type} [Fintype α] (f : (Fin 2 → α) → ℂ) :
    ∑ v, f v = ∑ i, ∑ j, f ![i,j] := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finTwoArrowEquiv α).symm _).symm

private lemma branches (f : (Fin 2 → Branch) → ℂ) :
    ∑ v, f v = ∑ a : Bool, ∑ b : Bool, f ![⟨a⟩,⟨b⟩] := by
  rw [sum_two, ← Equiv.sum_comp Branch.equivBool.symm]
  exact Finset.sum_congr rfl fun a _ => (Equiv.sum_comp Branch.equivBool.symm _).symm

variable (μ : Measure ℝ) [SFinite μ] (τ : ℝ → ℝ)

private lemma pair_sum (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ) (i j : Fin 4) :
    sumSK (μ.prod μ) (fun a b x y => entry d C K h i j a b (τ x) (τ y)) =
      if (i = left d ∧ j = right d) ∨ (i = right d ∧ j = left d) then
        sumSK (μ.prod μ) (fun a b x y => term d C K h a b (τ x) (τ y)) else 0 := by
  simp only [sumSK, entry_eq]
  by_cases e : i = left d ∧ j = right d
  · simp [e]
  by_cases f : i = right d ∧ j = left d
  · simp only [ite_eq_right e, ite_eq_left f, ite_eq_left (Or.inr f : (i = left d ∧ j = right d) ∨ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact integral_prod_swap (μ := μ) (ν := μ) (fun p => term d C K h a b (τ p.1) (τ p.2))
  · simp [e, f]

/-- The second-order coefficient with all 16 ordered vertex choices, four
branch pairs and the Dyson factorial, in a common integration chart τ. -/
def order (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ) :=
  (Expansion.bosonic rule).order 0 (basis C) (ext d) (fun _ => propagators K h)
    (μ.prod μ) (fun p => ![τ p.1, τ p.2])

theorem order_eq (d : Route) (C : Coeff) (K : ℝ → Legs) (h : ℝ → ℂ) :
    order μ τ d C K h =
      sumSK (μ.prod μ) (fun a b x y => term d C K h a b (τ x) (τ y)) := by
  unfold order Expansion.order
  rw [sum_two]
  simp only [branches]
  change (↑(Nat.factorial 2) : ℂ)⁻¹ * (∑ i, ∑ j, sumSK (μ.prod μ)
    (fun a b x y => entry d C K h i j a b (τ x) (τ y))) = _
  simp_rw [pair_sum]
  generalize sumSK _ _ = r
  cases d <;> norm_num [Fin.sum_univ_succ, left, right, Nat.factorial] <;> ring

end MWZ.Dyson
