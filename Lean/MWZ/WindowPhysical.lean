module
public import MWZ.WindowFamily

/-! Checks against the original graph classification, the vacuum
quantization theorem and the original two-site integral conventions. -/
open Clock Clock.Bulk QFT.Wick MWZ.FreeModes Filter Set Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window
open MWZ.Classification

/-- Classify the words which occur here, up to reversal of all charges
and permutation of the vertices. This is a statement about field content,
not about which momenta are soft. -/
def Families : Prop :=
  ∀ {n : ℕ} (e : List ℕ) (v : Fin n → List ℕ) (_hn : 1 < n)
    (_he : ∀ x ∈ e, x < 5) (_hv : ∀ i, allowed (profile (v i)))
    (_hα : ((profiles v).map degree).sum = 2)
    {r : Partners (word e v)} , r ∈ wickRule.select 0 (word e v) →
    let X := profiles v
    (e.length = 3 → SameClass X (profiles T.words) ∨ SameClass X (profiles U.words)) ∧
    (e.length = 4 → SameClass X (profiles A.words) ∨ SameClass X (profiles B.words) ∨
      SameClass X (profiles C.words) ∨ SameClass X (profiles D.words) ∨
      SameClass X (profiles E.words))

theorem families : Families := by
  intro n e v hn he hv hα r hr
  exact exchanges e v hn he hv hα hr

/-- The phase choice of a canonically normalized free solution cancels
for each of the two kinds of line used in input, including a time derivative. -/
def VacuumLines (p : Model) : Prop :=
  ∀ k : Vec, 0 < mag k →
    let M := p.M2+(1-p.c)*p.l^2
    Predictions (mag k) 0 (Light.u (mag k)) (Light.du (mag k)) ∧
    Predictions (mag k) M (BD.Schlafli.mode (mag k) p.m) (BD.Schlafli.dmode (mag k) p.m) ∧
    (∀ f v : Wave, Stationary (mag k) 0 f v → ∀ t : ℝ, t < 0 → ∀ q b a d : Bool,
      Tendsto (fun x => line x t b a (opPair q (f x) (insertAt f v d t))) (𝓝[<] 0)
        (𝓝 (external k d a t))) ∧
    (∀ f v : Wave, Stationary (mag k) M f v → ∀ t u : ℝ, t < 0 → u < 0 → ∀ q a b : Bool,
      line t u a b (opPair q (f t) (f u)) =
      line t u a b (heavy (modeAt p (some k) t) (modeAt p (some k) u)))

theorem free_inputs (p : Model) : VacuumLines p := by
  intro k hk
  have hm := model_inputs p.α p.Λ p.M2 p.c p.l p.scale_pos p.principal
  have hp := hm.2.1 (mag k) hk
  refine ⟨hp.1,hp.2,?_,?_⟩
  · intro f v h t ht q b a d
    have leg := hm.2.2.2.1 (mag k) hk f v h t ht q b a
    cases d
    · rw [show external k false a t = (Dyson.leg (mag k) a).f t from
        Dyson.external_eq (fun _ => mag k) (i := 0) hk a t]
      exact leg.1
    · rw [show external k true a t = (Dyson.leg (mag k) a).v t from
        Dyson.slope_eq (fun _ => mag k) (i := 0) hk a ht]
      exact leg.2
  · intro f v h t u ht hu q a b
    exact hm.2.2.1 (mag k) hk f v h t u ht hu q false false a b

/-- Pointwise comparison to the original (a₁) expression, on each branch. -/
theorem direct_check (p : Model) (k : Mom) (a : Signs 2) (t : Times 2) :
    rhsA p k true none none a t + rhsA p k false none none a t =
    direct (t 0) (t 1) (a 0) (a 1) p.α p.Λ (z p (t 0)) (z p (t 1))
      (Dyson.join .collapsed (Light.external fun i => mag (k i)) (t 0) (t 1))
      (heavy (modeAt p (some (k 0+k 1)) (t 0)) (modeAt p (some (k 0+k 1)) (t 1))) := by
  have hz (x : ℝ) : z p x = Modes.osc p.l (-x) := Action.conformal _ _
  simp [rhsA,direct,evaluate,count,legs,Dyson.join,prop,Dline,modeAt,ins,phase_sign,
    factor,charge,external,timeFlag,Light.external,hz,map_ofNat]
  ring_nf

/-- Independent comparison with the former two-site quartic/mixing
integral in the displayed orientation, including the derivative mixing. -/
theorem single_check (p : Model) (k : Mom) (a : Signs 2) (t : Times 2) :
    rhsD p k true false a t + rhsD p k true true a t =
    quarticMix (t 0) (t 1) (a 0) (a 1) p.α p.Λ p.c p.l (Dyson.scale (t 1))
      p.BG (z p (t 0)) (z p (t 1))
      (Dyson.join .single (Light.external fun i => mag (k i)) (t 0) (t 1))
      (Light.slope (fun i => mag (k i)) (t 1) 3)
      (heavy (modeAt p (some (k 3)) (t 0)) (modeAt p (some (k 3)) (t 1))) := by
  have hz (x : ℝ) : z p x = Modes.osc p.l (-x) := Action.conformal _ _
  simp [rhsD,quarticMix,evaluate,count,legs,Dyson.join,prop,Dline,modeAt,ins,phase_sign,
    factor,charge,external,Light.external,Light.slope,hz,map_ofNat,Function.update,
    Dyson.scale,div_eq_mul_inv,mul_inv_rev]
  ring_nf

theorem squeezed_check (p : Model) (k : Mom) (a : Signs 2) (t : Times 2) :
    rhsT p k true none false a t =
    tree .squeezed (t 0) (t 1) (a 0) (a 1) (-p.α/(2*(p.Λ:ℂ)^2) * z p (t 0))
      (I*p.α/p.Λ * conj (z p (t 1)))
      (routed (Light.external fun i => mag (k i)) (t 0) (t 1))
      (heavy (modeAt p (some (k 2)) (t 0)) (modeAt p (some (k 2)) (t 1))) := by
  have hz (x : ℝ) : z p x = Modes.osc p.l (-x) := Action.conformal _ _
  simp [rhsT,evaluate,count,legs,routed,prop,Dline,modeAt,ins,phase_sign,
    factor,charge,external,timeFlag,Light.external,hz]
  ring_nf

end MWZ.Window
