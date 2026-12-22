module
public import MWZ.WindowSoft

/-! Apply the finite-window estimate directly to the Dyson values of
(a), (b), (c) in the 12|34 channel. Only line 01 is replaced.
No comparison between different momentum routings is assumed. -/
open Clock Clock.Bulk Clock.BD.Schlafli MeasureTheory Set Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window
variable {n : ℕ} {p : Model} {g : Action.Grad} {pot f v : Wave}
  {w : Cutoffs} {k : Mom} {C₀ : ℝ}

lemma insertion_reg (p : Model) (a : Signs n) (i : Fin n) (s : Source) :
    ContinuousOn (fun t => ins p s (a i) (t i)) (box w n) :=
  continuousOn_const.mul ((continuous_factor p s).comp
    (show ContinuousOn (fun t : Times n => t i) (box w n) from (continuous_apply i).continuousOn)
    (fun _ ht => (Dyson.conformal w).negative _ (ht i (mem_univ i))))

lemma light_reg (a : Signs n) (i : Fin n) (d : Bool) (l : Vec) :
    ContinuousOn (fun t => external l d (a i) (t i)) (box w n) :=
  ((leg_cont l d (a i)).comp (continuous_apply i)).continuousOn

lemma hard_reg (p : Model) (a : Signs n) (i j : Fin n) {l : Vec} (hl : 0 < mag l) :
    ContinuousOn (fun t => prop p l a t i j) (box w n) :=
  line_reg (u := mode (mag l) p.m)
    (fun _ ht => ((free hl (Action.mu_pos p.principal).ne').d _ ht).continuousAt.continuousWithinAt)
    a i j

def weightA (p : Model) (k : Mom) (q : Bool) (x y : Option Bool) (a : Signs 2) (t : Times 2) :=
  4 * ins p (.charged q x (k 0) (k 1)) (a 0) (t 0) *
    ins p (.charged (!q) y (k 2) (k 3)) (a 1) (t 1) *
    external (k 0) (timeFlag x) (a 0) (t 0) *
    external (k 1) (timeFlag x) (a 0) (t 0) *
    external (k 2) (timeFlag y) (a 1) (t 1) *
    external (k 3) (timeFlag y) (a 1) (t 1)

theorem softA (h : EOM p g pot f v) (q : Bool) (x y : Option Bool)
    (hs : 0 < mag (k 0 + k 1))
    (e : Estimate p w (mag (k 0 + k 1)) C₀) :
    ‖dyson (window w) A (input p (f 0) (specA k q x y)) -
      segment w (weightA p k q x y) 0 1 (approxMode (mag (k 0+k 1)) p.m)‖ ≤
      size w (weightA p k q x y) * (C₀ * mag (k 0+k 1)^2) := by
  have eq : rhsA p k q x y = fun a t => weightA p k q x y a t *
      Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
    funext a t
    rfl
  rw [(diagramA h w k q x y hs).equality,eq]
  apply e (weightA p k q x y) 0 1
  intro a
  exact ((((((ContinuousOn.mul continuousOn_const (insertion_reg p a 0 (.charged q x (k 0) (k 1)))).mul
      (insertion_reg p a 1 (.charged (!q) y (k 2) (k 3)))).mul
      (light_reg a 0 (timeFlag x) (k 0))).mul
      (light_reg a 0 (timeFlag x) (k 1))).mul
      (light_reg a 1 (timeFlag y) (k 2))).mul
      (light_reg a 1 (timeFlag y) (k 3)))

def weightB (p : Model) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) (a : Signs 3) (t : Times 3) :=
  2 * ins p (.charged q x (k 0) (k 1)) (a 0) (t 0) *
    ins p (.current) (a 1) (t 1) *
    ins p (.mixing (!q) y) (a 2) (t 2) *
    external (k 0) (timeFlag x) (a 0) (t 0) *
    external (k 1) (timeFlag x) (a 0) (t 0) *
    external (k 2) true (a 1) (t 1) *
    external (k 3) y (a 2) (t 2) *
    prop p (k 3) a t 1 2

theorem softB (h : EOM p g pot f v) (q : Bool) (x : Option Bool) (y : Bool)
    (hs : 0 < mag (k 0 + k 1)) (h₃ : 0 < mag (k 3))
    (e : Estimate p w (mag (k 0 + k 1)) C₀) :
    ‖dyson (window w) B (input p (f 0) (specB k q x y)) -
      segment w (weightB p k q x y) 0 1 (approxMode (mag (k 0+k 1)) p.m)‖ ≤
      size w (weightB p k q x y) * (C₀ * mag (k 0+k 1)^2) := by
  have eq : rhsB p k q x y = fun a t => weightB p k q x y a t *
      Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
    funext a t
    unfold rhsB weightB prop; ring
  rw [(diagramB h w k q x y ⟨hs,h₃⟩).equality,eq]
  apply e (weightB p k q x y) 0 1
  intro a
  exact ((((((((ContinuousOn.mul continuousOn_const (insertion_reg p a 0 (.charged q x (k 0) (k 1)))).mul
      (insertion_reg p a 1 (.current))).mul
      (insertion_reg p a 2 (.mixing (!q) y))).mul
      (light_reg a 0 (timeFlag x) (k 0))).mul
      (light_reg a 0 (timeFlag x) (k 1))).mul
      (light_reg a 1 true (k 2))).mul
      (light_reg a 2 y (k 3))).mul
      (hard_reg p a 1 2 h₃))

def weightC (p : Model) (k : Mom) (q : Bool) (x y : Bool) (a : Signs 4) (t : Times 4) :=
  ins p (.current) (a 0) (t 0) *
    ins p (.current) (a 1) (t 1) *
    ins p (.mixing q x) (a 2) (t 2) *
    ins p (.mixing (!q) y) (a 3) (t 3) *
    external (k 0) true (a 0) (t 0) *
    external (k 1) x (a 2) (t 2) *
    external (k 2) true (a 1) (t 1) *
    external (k 3) y (a 3) (t 3) *
    prop p (k 1) a t 0 2 * prop p (k 3) a t 1 3

theorem softC (h : EOM p g pot f v) (q : Bool) (x y : Bool)
    (hs : 0 < mag (k 0 + k 1)) (h₁ : 0 < mag (k 1)) (h₃ : 0 < mag (k 3))
    (e : Estimate p w (mag (k 0 + k 1)) C₀) :
    ‖dyson (window w) C (input p (f 0) (specC k q x y false)) -
      segment w (weightC p k q x y) 0 1 (approxMode (mag (k 0+k 1)) p.m)‖ ≤
      size w (weightC p k q x y) * (C₀ * mag (k 0+k 1)^2) := by
  have eq : rhsC p k q x y false = fun a t => weightC p k q x y a t *
      Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
    funext a t
    simp only [rhsC,weightC,prop,Bool.false_eq_true,↓reduceIte,add_zero]; ring
  rw [(diagramC h w k q x y false ⟨hs,h₁,h₃,by simp⟩).equality,eq]
  apply e (weightC p k q x y) 0 1
  intro a
  exact (((((((((ContinuousOn.mul (insertion_reg p a 0 (.current)) (insertion_reg p a 1 (.current))).mul
      (insertion_reg p a 2 (.mixing q x))).mul
      (insertion_reg p a 3 (.mixing (!q) y))).mul
      (light_reg a 0 true (k 0))).mul
      (light_reg a 2 x (k 1))).mul
      (light_reg a 1 true (k 2))).mul
      (light_reg a 3 y (k 3))).mul
      (hard_reg p a 0 2 h₁)).mul
      (hard_reg p a 1 3 h₃))

end MWZ.Window
