module
public import MWZ.OriginalAction
public import MWZ.OriginalSoft

/-! Actual light and massive modes, both signs of the charge, no
assumption on λ−μ. These are ordinary functions on ordered sectors.
There is no differentiation of a step function. -/
open Clock Clock.Bulk Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original

def CorrectDot (U : Mode) :=
  ∀ t : ℝ, t < 0 → HasDerivAt U.val (-U.dot t / (t:ℂ)) t

lemma bar_dot {U : Mode} (h : CorrectDot U) : CorrectDot (bar U) := by
  intro t ht
  apply (h t ht).star.congr_deriv
  simp [bar]

lemma heavy_dot {m k : ℝ} (l : ℝ) (b : Bool) (hm : 0 < m) (hk : 0 < k) :
    CorrectDot (massive l m k b) := by
  cases b
  · exact fun _ ht => rotate_derivative l (BD.Schlafli.free hk hm.ne') ht
  · exact bar_dot (U := rotateLeg (-l) (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m))
      (fun _ ht => rotate_derivative (-l) (BD.Schlafli.free hk hm.ne') ht)

lemma light_dot (p : Window.Vec) (s : Bool) : CorrectDot (lightLeg p s) := by
  intro t ht
  apply (Light.external_deriv (fun _ => Window.mag p) t 0 s).congr_deriv
  have hn := ofReal_ne_zero.mpr ht.ne
  change Window.external p true s t = -(-(t:ℂ) * Window.external p true s t) / (t:ℂ)
  field_simp

/-- A local check directly on the mixed part of the original action. -/
theorem from_action (p : Window.Model) (k q r : Window.Vec)
    (s b d : Bool) (V : ℂ) (a : ℝ) (ha : a < 0) (hk : 0 < Window.mag k)
    (hq : 0 < Window.mag q) (hr : 0 < Window.mag r) :
    let U := lightLeg k s
    let H := massive p.l p.m (Window.mag q) b
    let J := massive (-p.l) p.m (Window.mag r) d
    CorrectDot U ∧ CorrectDot H ∧ CorrectDot J ∧
    IntegrableOn (measureVertex (fourierBlock k q r U H J p.BG (conj p.BG)
      V p.M2 p.c p.α p.Λ p.l)) (Ioo a 0) := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  exact ⟨light_dot _ _,heavy_dot _ _ hm hq,heavy_dot _ _ hm hr,
    (block_bound _ _ _ (light_ok hk s) (massive_ok _ _ hm hq) (massive_ok _ _ hm hr)
      _ _ _ _ _ _ _ _ (ofReal_ne_zero.mpr p.scale_pos.ne')).integrable ha⟩

/-- Per ordered sector. A hard momentum argument is required positive
only when it labels a propagating mode. Momentum routings are arbitrary
so any assignment satisfying the diagram conservation laws is included. -/
theorem exchange (p : Window.Model) (k : Fin 4 → Window.Vec) (a : Fin 4 → Bool)
    (r : Fin 6 → ℝ) (b d : Fin 6 → Bool) (z : Fin 6 → ℂ) (left right : Bool)
    (hk : ∀ i, 0 < Window.mag (k i)) (hr : ∀ i, 0 < r i) :
    let U := fun i => lightLeg (k i) (a i)
    let H := fun i => massive (if b i then p.l else -p.l) p.m (r i) (d i)
    let c : ℂ := p.c
    let l : ℂ := p.l
    let cL := if left then c else -c
    let cR := if right then c else -c
    Safe ![direct (z 0) (U 0) (U 1) (H 0), direct (z 1) (U 2) (U 3) (H 1)] ∧
    Safe ![direct (z 0) (U 0) (U 1) (H 0), current c l (z 1) (z 2) (U 2) (H 1) (H 2),
      mixing cR l (z 3) (U 3) (H 3)] ∧
    Safe ![mixing cL l (z 0) (U 0) (H 0), current c l (z 1) (z 2) (U 1) (H 1) (H 2),
      current c l (z 3) (z 4) (U 2) (H 3) (H 4), mixing cR l (z 5) (U 3) (H 5)] ∧
    Safe ![mixing cL l (z 0) (U 0) (H 0), neutral (z 1) (U 1) (U 2) (H 1) (H 2),
      mixing cR l (z 3) (U 3) (H 3)] := by
  intro U H c l cL cR
  have h (i : Fin 6) : HeavyOK (H i) :=
    massive_ok _ _ (Action.mu_pos p.principal) (hr i)
  have u (i : Fin 4) : LightOK (U i) := light_ok (hk i) _
  exact diagrams _ _ _ _ _ _ _ _ cL cR (u 0) (u 1) (u 2) (u 3)
    (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)

end MWZ.Original
