module
public import MWZ.Principles
public import MWZ.WindowOrder

/-! Local coupling and momentum factors in the rotated theory. The two
derivative monomials of a gradient pair are kept separate until summation. -/
open Complex Clock MeasureTheory Set
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window

abbrev Vec := Fin 3 → ℝ
def scalar (p q : Vec) := ∑ i, p i * q i
def mag (p : Vec) := Real.sqrt (scalar p p)

/-- Mixed Fourier coefficient in the gradient square. Use the same sign
for the spatial phases of both boundary legs. -/
def grad (p : Vec) (x v : ℂ) (η : ℝ) : Action.Grad :=
  Fin.cons (-(η:ℂ)*v) (fun i => I*(p i:ℂ)*x)

def metric (η : ℝ) : Action.Grad :=
  Fin.cons (-1) (fun _ => (η:ℂ)^2)

theorem plane_derivative (k : ℝ) (x : ℂ) :
    HasDerivAt (fun u : ℝ => exp (I*k*u)*x) (I*k*x) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (I*(k:ℂ))).cexp.mul_const x)

theorem polarized (p q : Vec) (x y v w : ℂ) (η : ℝ) :
    Action.normSq (metric η) (grad p x v η + grad q y w η) -
      Action.normSq (metric η) (grad p x v η) -
      Action.normSq (metric η) (grad q y w η) =
      2 * (-(η:ℂ)^2 * (v*w + scalar p q*x*y)) := by
  simp [Action.normSq,metric,grad,scalar,Fin.sum_univ_succ]
  ring_nf
  simp [I_sq]
  ring

structure Model where
  α : ℝ
  Λ : ℝ
  c : ℝ
  l : ℝ
  M2 : ℝ
  scale_pos : 0 < Λ
  principal : 9/4 < M2 + (1-c)*l^2

def Model.m (p : Model) := Action.mu p.M2 p.c p.l
def Model.BG (p : Model) := χ p.α p.l p.m

/-- A derivative pair is evaluated in its time and space components.
false = temporal, true = spatial. -/
inductive Source where
  | charged (q : Bool) (d : Option Bool) (k j : Vec)
  | mixing (q dot : Bool)
  | current
  | contact (q : Bool)
  | neutral (space : Bool) (k j : Vec)

def fac (s : Bool) (k j : Vec) (η : ℝ) : ℂ :=
  -(η:ℂ)^2 * (if s then (scalar k j:ℂ) else 1)

theorem gradient_rule (k j : Vec) (x y v w : ℂ) (η : ℝ) :
    Action.normSq (metric η) (grad k x v η + grad j y w η) -
      Action.normSq (metric η) (grad k x v η) -
      Action.normSq (metric η) (grad j y w η) =
    2 * (fac false k j η * v*w + fac true k j η * x*y) := by
  rw [polarized]; simp [fac]; ring

def slot (q : Bool) : ℂ := if q then 1 else 0
def z (p : Model) (η : ℝ) := Dyson.phaseAt p.l η

/-- Sample the Taylor polynomials derived in Action.from_original. The
background argument is the value at t=0 of the solution to the variational problem. -/
def sample (p : Model) (b : ℂ) (η : ℝ) : Source → ℂ
  | .charged q d k j => Action.cubic p.c p.α p.Λ p.l (z p η) (conj (z p η)) b (conj b)
      (if d.isSome then 0 else 1) 0 (d.elim 0 fun s => fac s k j η) (slot q) (slot (!q))
  | .mixing q r => Action.mixing p.c p.α p.Λ p.l (z p η) (conj (z p η)) b (conj b)
      (slot (!r)) (slot r / Dyson.scale η) (slot q) (slot (!q))
  | .current => Action.cubic p.c p.α p.Λ p.l (z p η) (conj (z p η)) b (conj b)
      0 (1 / (Dyson.scale η:ℂ)) 0 1 1
  | .contact q => Action.quartic p.c p.α p.Λ (z p η) (conj (z p η)) 1 0 (slot q) (slot (!q))
  | .neutral s k j => Action.quartic p.c p.α p.Λ (z p η) (conj (z p η)) 0 (fac s k j η) 1 1

def charge (q : Bool) (x : ℂ) := if q then x else conj x

/-- Independent target vertices, with time derivatives on the boundary
lines and powers of a from d/dt = a⁻¹ d/dη. Measure at every vertex is a⁴ dη. -/
def factor (p : Model) (η : ℝ) : Source → ℂ
  | .charged q none _ _ => charge q (-p.α/(2*(p.Λ:ℂ)^2) * Modes.osc p.l (-η))
  | .charged q (some s) k j =>
      charge q ((1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2 * Modes.osc p.l (-η)) * fac s k j η
  | .mixing q false => charge q (-I*p.α/(p.Λ:ℂ) * Modes.osc p.l (-η))
  | .mixing q true =>
      charge q (-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ) * Modes.osc p.l (-η)) * (-(η:ℂ))
  | .current => -2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ) * (-(η:ℂ))
  | .contact q => charge q (I*p.α/(6*(p.Λ:ℂ)^3) * Modes.osc p.l (-η))
  | .neutral s k j => (1-(p.c:ℂ))/(p.Λ:ℂ)^2 * fac s k j η

theorem sample_eq (p : Model) (η : ℝ) (x : Source) :
    sample p p.BG η x = factor p η x := by
  have hz : z p η = Modes.osc p.l (-η) := Action.conformal _ _
  cases x with
  | charged q d k j =>
    cases d <;> cases q <;>
      simp [sample,Action.cubic,slot,factor,charge,map_ofNat,hz] <;> ring
  | mixing q r =>
    cases q <;> cases r <;>
      simp [sample,Action.mixing,slot,factor,charge,map_ofNat,hz,Dyson.scale] <;> ring
  | current => simp [sample,Action.cubic,factor,Dyson.scale]; ring
  | contact q => cases q <;> simp [sample,Action.quartic,slot,factor,charge,map_ofNat,hz]; ring
  | neutral s k j => simp [sample,Action.quartic,factor]

theorem continuous_factor (p : Model) (x : Source) :
    ContinuousOn (fun η => factor p η x) (Iio 0) := by
  have hz : ContinuousOn (fun η => Modes.osc p.l (-η)) (Iio 0) := by
    exact (Dyson.phase_continuous p.l).congr (fun η _ => (Action.conformal _ _).symm)
  have hf (s : Bool) (k j : Vec) : Continuous (fac s k j) := by
    unfold fac; fun_prop
  cases x with
  | charged q d k j =>
    cases d <;> cases q <;> simp only [factor,charge,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  | mixing q r =>
    cases q <;> cases r <;> simp only [factor,charge,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  | contact q => cases q <;> simp only [factor,charge,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  | _ => simp only [factor]; fun_prop

/-- The stationary background in the model determines all Taylor samples. -/
def EOM (p : Model) (g : Action.Grad) (pot f v : Wave) :=
  g 0 = -1 ∧ Action.Euler p.α p.Λ p.M2 p.c p.l g pot f v ∧ Action.PastBound f v

theorem EOM.read {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v) :
    Action.VertexExpansion p.α p.Λ p.M2 p.c p.l g f ∧
    ∀ η x, sample p (f 0) η x = factor p η x := by
  refine ⟨Action.vertices_of_euler h.1 p.scale_pos p.principal h.2.1 h.2.2,?_⟩
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have e : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  rw [e]; exact sample_eq p

end MWZ.Window
