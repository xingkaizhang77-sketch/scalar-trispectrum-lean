module
public import MWZ.FromAction

/-! Three and four insertions. Check the actual Wick words and integrate
out mixing leaves with the remaining hard times and branches fixed. -/
open Complex QFT.InIn QFT.Wick MeasureTheory
@[expose] public noncomputable section
namespace MWZ.Higher

/-- Labels 1–4 distinguish momentum groups. 5 and 6 are opposite charges. -/
def rule : PairingRule ℕ where
  allowSelf := false
  contracts i j := if i < 5 then i == j else (i == 5 && j == 6) || (i == 6 && j == 5)

variable {n : ℕ}
def graphs (e : List ℕ) (f : Fin n → List ℕ) :=
  let w := word e f
  (rule.select 0 w).map (graph w)

def b : Fin 3 → List ℕ := ![[1,1,5],[3,6,5],[4,6]]
def c : Fin 4 → List ℕ := ![[1,6,5],[3,6,5],[2,5],[4,6]]
def e : Fin 3 → List ℕ := ![[1,1,6,5],[3,5],[4,6]]
def bis : Fin 3 → List ℕ := ![[1,6,5],[2,5],[3,6]]

def gb : Graph ℕ 3 := [.boundary 0 0 1 1, .boundary 1 0 1 1, .boundary 2 1 3 3,
  .boundary 3 2 4 4, .bulk 0 1 5 6, .bulk 1 2 5 6]
def ge : Graph ℕ 3 := [.boundary 0 0 1 1, .boundary 1 0 1 1, .boundary 2 1 3 3,
  .boundary 3 2 4 4, .bulk 0 1 6 5, .bulk 0 2 5 6]
def gs : Graph ℕ 3 := [.boundary 0 0 1 1, .boundary 1 1 2 2, .boundary 2 2 3 3,
  .bulk 0 1 6 5, .bulk 0 2 5 6]
def gc (crossed : Bool) : Graph ℕ 4 :=
  [.boundary 0 0 1 1, .boundary 1 2 2 2, .boundary 2 1 3 3, .boundary 3 3 4 4] ++
    if crossed then [.bulk 0 1 6 5, .bulk 0 3 5 6, .bulk 1 2 6 5]
    else [.bulk 0 2 6 5, .bulk 0 1 5 6, .bulk 1 3 5 6]

theorem trees_b : graphs [1,1,3,4] b = [gb,gb] := by decide +kernel
theorem trees_e : graphs [1,1,3,4] e = [ge,ge] := by decide +kernel
theorem trees_bis : graphs [1,2,3] bis = [gs] := by decide +kernel
theorem trees_c : graphs [1,2,3,4] c = [gc true,gc false] := by decide +kernel

/-- D can depend on the routing, in particular on the internal momentum
in the direct and crossed assignments of (c). -/
def kernel (K : Legs) (D : Graph ℕ n → Fin n → Fin n → Pair) : Kernel ℕ n where
  time := id
  boundary i _ _ _ := ⟨K i false, K i true⟩
  bulk G _ i j _ _ _ _ := D G i j

def value (ext : List ℕ) (f : Fin n → List ℕ) (V : Fin n → ℂ) (K : Legs)
    (D : Graph ℕ n → Fin n → Fin n → Pair) (a : Fin n → Bool) (t : Fin n → ℝ) :=
  (Expansion.bosonic rule).integrand 0 ext (fun i => ⟨f i, fun _ _ => V i⟩)
    (kernel K D) (fun i => ⟨a i⟩) t

def factors (V : Fin n → ℂ) (a : Fin n → Bool) := ∏ i, phase (a i)*V i

private lemma expand (ext : List ℕ) (f : Fin n → List ℕ) (V : Fin n → ℂ) (K : Legs)
    (D : Graph ℕ n → Fin n → Fin n → Pair) (a : Fin n → Bool) (t : Fin n → ℝ) :
    value ext f V K D a t = factors V a * ((graphs ext f).map fun G =>
      (kernel K D).product (fun _ => false) G (fun i => ⟨a i⟩) t).sum := by
  rw [value, Expansion.unsigned_integrand]
  rfl

private lemma boundary (K : Legs) (a : Bool) (i : ℕ) :
    propagator true true a (K i true) (K i false) = K i a := by cases a <;> rfl

variable (V : Fin 3 → ℂ) (K : Legs) (D : Fin 3 → Fin 3 → Pair) (a : Fin 3 → Bool)
  (t : Fin 3 → ℝ)

theorem at_b : value [1,1,3,4] b V K (fun _ => D) a t =
    2*factors V a * (K 0 (a 0)*K 1 (a 0)*K 2 (a 1)*K 3 (a 2)) *
    line (t 0) (t 1) (a 0) (a 1) (D 0 1) * line (t 1) (t 2) (a 1) (a 2) (D 1 2) := by
  rw [expand, trees_b]
  simp [Kernel.product, gb, List.mapIdx_cons, Kernel.edge, kernel, contourPropagator_boson,
    Pair.reverse, TimeOrder.ofTimes, TimeOrder.first, Branch.forward, line, boundary]
  ring

theorem at_e : value [1,1,3,4] e V K (fun _ => D) a t =
    2*factors V a * (K 0 (a 0)*K 1 (a 0)*K 2 (a 1)*K 3 (a 2)) *
    line (t 0) (t 1) (a 0) (a 1) (D 0 1) * line (t 0) (t 2) (a 0) (a 2) (D 0 2) := by
  rw [expand, trees_e]
  simp [Kernel.product, ge, List.mapIdx_cons, Kernel.edge, kernel, contourPropagator_boson,
    Pair.reverse, TimeOrder.ofTimes, TimeOrder.first, Branch.forward, line, boundary]
  ring

theorem at_bis : value [1,2,3] bis V K (fun _ => D) a t =
    factors V a * (K 0 (a 0)*K 1 (a 1)*K 2 (a 2)) *
    line (t 0) (t 1) (a 0) (a 1) (D 0 1) * line (t 0) (t 2) (a 0) (a 2) (D 0 2) := by
  rw [expand, trees_bis]
  simp [Kernel.product, gs, List.mapIdx_cons, Kernel.edge, kernel, contourPropagator_boson,
    Pair.reverse, TimeOrder.ofTimes, TimeOrder.first, Branch.forward, line, boundary]
  ring

theorem at_c (V : Fin 4 → ℂ) (K : Legs) (D : Graph ℕ 4 → Fin 4 → Fin 4 → Pair)
    (a : Fin 4 → Bool) (t : Fin 4 → ℝ) :
    let L := fun r (i j : Fin 4) => line (t i) (t j) (a i) (a j) (D (gc r) i j)
    value [1,2,3,4] c V K D a t =
      factors V a * (K 0 (a 0)*K 1 (a 2)*K 2 (a 1)*K 3 (a 3)) *
      (L true 0 1 * L true 0 3 * L true 1 2 + L false 0 1 * L false 0 2 * L false 1 3) := by
  dsimp only
  rw [expand, trees_c]
  simp [Kernel.product, gc, List.mapIdx_cons, Kernel.edge, kernel, contourPropagator_boson,
    Pair.reverse, TimeOrder.ofTimes, TimeOrder.first, Branch.forward, line, boundary]
  ring

open scoped ComplexConjugate

/-- Diagram (b₁), (+,−) at A,B. Measures at A,B,C include a⁴,a³,a⁴
respectively, so the derivative at B acts in conformal time. -/
def bOne (α Λ c₀ l : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs) (K' : ℝ → Bool → ℂ)
    (P Q : ℝ → ℝ → Pair) (x y u : ℝ) (s : Bool) :=
  let V := Dyson.source α Λ z
  let U := Action.cubic c₀ α Λ l (z y) (conj (z y)) 0 0 0 1 0 1 1
  value [1,1,3,4] b ![V 0 x,U,V 3 u]
    (fun i => if i = 2 then K' y else if i = 3 then K u 3 else K x i)
    (fun _ i _ => if i = 0 then P x y else Q y u) ![true,false,s] ![x,y,u]

/-- (3.21) and (3.22), including the sign and the normalization of the
internal mixed line. x,y are left free for both hard integrations. -/
theorem integrate_b (α Λ c₀ l : ℝ) (z : ℝ → ℂ) (K : ℝ → Legs) (K' : ℝ → Bool → ℂ)
    (P Q : ℝ → ℝ → Pair) (x y : ℝ) (ν : Measure ℝ) :
    (∑ s : Bool, ∫ u, bOne α Λ c₀ l z K K' P Q x y u s ∂ν) =
      2*(1-(c₀:ℂ))*l*α/(Λ:ℂ)^3 * z x * line x y true false (P x y) *
      K x 0 true * K x 1 true * K' y false *
      mix ν α Λ z (fun t _ => K t 3) Q false y := by
  rw [mix, mixed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [bOne]
  rw [at_b]
  simp [Dyson.source, Action.cubic, Action.mixing, factors, Fin.prod_univ_succ,
    phase_sign, sign, div_eq_mul_inv, ← inv_pow]
  ring_nf
  simp [I_sq]
  split <;> ring

/-- Nested SK integrations for the two independent leaves in (e), in
bispectrum (b), and for each fixed routing of (c). -/
theorem two_leaves (μ ν : Measure ℝ) (U : ℂ)
    (P Q : Bool → Bool → ℝ → ℝ → ℂ) (a b : Bool) (x y : ℝ) :
    (∑ i : Bool, ∫ t, ∑ j : Bool, ∫ u,
      U * (phase i * P a i x t) * (phase j * Q b j y u) ∂ν ∂μ) =
      U * mixed μ P a x * mixed ν Q b y := by
  simp only [mixed, integral_const_mul, ← Finset.mul_sum, integral_mul_const, ← Finset.sum_mul]

end MWZ.Higher
