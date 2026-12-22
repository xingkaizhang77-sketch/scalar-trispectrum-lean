module
public import MWZ.OriginalExtract

/-! Construct the integrands of the three section-4 topologies from the
action differences. Routing, endpoint modes and SK sectors are explicit
arguments. No vertex coefficient is an input. -/
open Complex Clock
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original

theorem direct_product (p : Window.Model) (u v w x q r : Window.Vec)
    (A B C D H J : Mode) (t s : ℝ) :
    directAt p false u v q A B H t * directAt p true w x r C D J s =
      (4 * (p.c:ℂ)^2 * ↑(Complex.normSq p.BG) / (p.Λ:ℂ)^4) *
        (H.val t * J.val s) * grad (Window.scalar u v) A B t *
          grad (Window.scalar w x) C D s := by
  rw [direct_eq,direct_eq,← Complex.mul_conj]
  simp only [Bool.false_eq_true,↓reduceIte,direct]
  ring

/-- z specifies the two endpoint charges. The six heavy slots allow
independent routing and conjugation at each end of up to three lines.
The momenta of a physical routing are a specialization. -/
def verticesOK (p : Window.Model) (k : Fin 4 → Window.Vec) (r : Fin 6 → Window.Vec)
    (z : Fin 2 → Bool) (U : Fin 4 → Mode) (H : Fin 6 → Mode) : Prop :=
  let A := directAt p (z 0) (k 0) (k 1) (r 0) (U 0) (U 1) (H 0)
  let B := directAt p (z 1) (k 2) (k 3) (r 1) (U 2) (U 3) (H 1)
  let C := currentAt p (k 2) (r 1) (r 2) (U 2) (H 1) (H 2)
  let D := mixAt p (z 1) (k 3) (r 3) (U 3) (H 3)
  let E := mixAt p (z 0) (k 0) (r 0) (U 0) (H 0)
  let F := currentAt p (k 1) (r 1) (r 2) (U 1) (H 1) (H 2)
  let G := currentAt p (k 2) (r 3) (r 4) (U 2) (H 3) (H 4)
  let J := mixAt p (z 1) (k 3) (r 5) (U 3) (H 5)
  Safe ![A,B] ∧ Safe ![A,C,D] ∧ Safe ![E,F,G,J]

theorem vertex_bounds (p : Window.Model) (k : Fin 4 → Window.Vec) (r : Fin 6 → Window.Vec)
    (z : Fin 2 → Bool) (U : Fin 4 → Mode) (H : Fin 6 → Mode)
    (u : ∀ i, LightOK (U i)) (h : ∀ i, HeavyOK (H i)) :
    verticesOK p k r z U H := by
  have a (i j : Fin 4) (b : Bool) (l : Fin 6) :
      Falls 7 (directAt p b (k i) (k j) (r l) (U i) (U j) (H l)) := by
    rw [direct_eq]
    exact (direct_bound _ (u i) (u j) (h l)).scale _
  have d (i : Fin 4) (b : Bool) (l : Fin 6) :
      Falls 7 (mixAt p b (k i) (r l) (U i) (H l)) := by
    rw [mix_eq]
    exact (mixing_bound _ _ _ (u i) (h l)).scale _
  have e (i : Fin 4) (l j : Fin 6) :
      Falls 7 (currentAt p (k i) (r l) (r j) (U i) (H l) (H j)) := by
    rw [current_eq]
    exact ((current_bound _ _ _ _ (u i) (h l) (h j)).scale _).weaken (by decide)
  unfold verticesOK
  refine ⟨safe ?_,safe ?_,safe ?_⟩
  · intro i; fin_cases i
    · exact a 0 1 (z 0) 0
    · exact a 2 3 (z 1) 1
  · intro i; fin_cases i
    · exact a 0 1 (z 0) 0
    · exact e 2 1 2
    · exact d 3 (z 1) 3
  · intro i; fin_cases i
    · exact d 0 (z 0) 0
    · exact e 1 1 2
    · exact e 2 3 4
    · exact d 3 (z 1) 5

theorem action_exchange (p : Window.Model) (k : Fin 4 → Window.Vec)
    (r : Fin 6 → Window.Vec) (a : Fin 4 → Bool) (b d : Fin 6 → Bool)
    (z : Fin 2 → Bool) (hk : ∀ i, 0 < Window.mag (k i)) (hr : ∀ i, 0 < Window.mag (r i)) :
    let U := fun i => lightLeg (k i) (a i)
    let H := fun i => massive (if b i then p.l else -p.l) p.m (Window.mag (r i)) (d i)
    (∀ i, CorrectDot (U i)) ∧ (∀ i, CorrectDot (H i)) ∧ verticesOK p k r z U H := by
  intro U H
  have hm : 0 < p.m := Action.mu_pos p.principal
  exact ⟨fun _ => light_dot _ _,fun i => heavy_dot _ _ hm (hr i),
    vertex_bounds p k r z U H (fun i => light_ok (hk i) _) (fun i => massive_ok _ _ hm (hr i))⟩

end MWZ.Original
