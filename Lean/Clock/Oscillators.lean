module
public import Clock.Canonical

/-! A pair of Fourier oscillators in the occupation-number representation.
The two slots describe particle and antiparticle (or opposite momenta
of a real field). All formulas are local in the coefficients. The field
operators preserve the finite-particle space. No bounded-operator or
infinite-sum identity is assumed. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Oscillator

abbrev State := ℕ → ℕ → ℂ
abbrev Op := State → State

def FiniteParticle (ψ : State) : Prop := ∃ N : ℕ, ∀ n m : ℕ, N < n+m → ψ n m = 0

def basis (a b : ℕ) : State := fun n m => if a = n ∧ b = m then 1 else 0
def vacuum : State := basis 0 0

def weight (n : ℕ) : ℂ := ↑(Real.sqrt n)
def lower₁ (ψ : State) : State := fun n m => weight (n+1) * ψ (n+1) m
def raise₁ (ψ : State) : State := fun n m => weight n * ψ (n-1) m
def lower₂ (ψ : State) : State := fun n m => weight (m+1) * ψ n (m+1)
def raise₂ (ψ : State) : State := fun n m => weight m * ψ n (m-1)

def phi (A : ℂ) : Op := fun ψ n m => A * lower₁ ψ n m + conj A * raise₂ ψ n m
def dagger (A : ℂ) : Op := fun ψ n m => conj A * raise₁ ψ n m + A * lower₂ ψ n m

def expect (X Y : Op) : ℂ := X (Y vacuum) 0 0

def CCR (A B : ℂ) : Prop :=
  ∀ (ψ : State) (n m : ℕ), phi A (dagger B ψ) n m - dagger B (phi A ψ) n m = I * ψ n m

lemma weight_sq (n : ℕ) : weight n ^ 2 = n := by
  rw [weight,← ofReal_pow,Real.sq_sqrt (by positivity),ofReal_natCast]

theorem vacuum_state : FiniteParticle vacuum ∧ vacuum 0 0 = 1 ∧
    lower₁ vacuum = 0 ∧ lower₂ vacuum = 0 := by
  refine ⟨⟨0,fun n m h => ?_⟩,by simp [vacuum,basis],?_,?_⟩
  · simp only [vacuum,basis,ite_eq_right (by omega : ¬ (0 = n ∧ 0 = m))]
  · funext n m; simp [lower₁,vacuum,basis]
  · funext n m; simp [lower₂,vacuum,basis]

theorem finite_fields (A : ℂ) {ψ : State} (h : FiniteParticle ψ) :
    FiniteParticle (phi A ψ) ∧ FiniteParticle (dagger A ψ) := by
  obtain ⟨N,f⟩ := h
  constructor <;> refine ⟨N+1,?_⟩ <;> intro n m hnm
  · simp only [phi,lower₁,raise₂,f (n+1) m (by omega),f n (m-1) (by omega),mul_zero,add_zero]
  · simp only [dagger,raise₁,lower₂,f (n-1) m (by omega),f n (m+1) (by omega),mul_zero,add_zero]

private lemma adjoint₁ (a b n m : ℕ) :
    lower₁ (basis a b) n m = conj (raise₁ (basis n m) a b) := by
  cases a
  · simp [lower₁,raise₁,weight,basis]
  · simp [lower₁,raise₁,weight,basis]
    split <;> split <;> first | omega | simp_all

private lemma adjoint₂ (a b n m : ℕ) :
    raise₂ (basis a b) n m = conj (lower₂ (basis n m) a b) := by
  cases m
  · simp [lower₂,raise₂,weight,basis]
  · simp [lower₂,raise₂,weight,basis]
    split <;> split <;> first | omega | simp_all

/-- Conjugate-transpose relation on all occupation-number matrix elements. -/
theorem adjoint (A : ℂ) (a b n m : ℕ) :
    phi A (basis a b) n m = conj (dagger A (basis n m) a b) := by
  rw [phi,dagger,adjoint₁,adjoint₂,map_add,map_mul,map_mul,starRingEnd_self_apply]

private lemma twice₁ (ψ : State) (n m : ℕ) :
    weight n * weight ((n-1)+1) * ψ ((n-1)+1) m = (n:ℂ)*ψ n m := by
  cases n
  · simp [weight]
  · rw [Nat.add_sub_cancel,← pow_two,weight_sq]

private lemma twice₂ (ψ : State) (n m : ℕ) :
    weight m * weight ((m-1)+1) * ψ n ((m-1)+1) = (m:ℂ)*ψ n m := by
  cases m
  · simp [weight]
  · rw [Nat.add_sub_cancel,← pow_two,weight_sq]

theorem commutator (A B : ℂ) (ψ : State) (n m : ℕ) :
    phi A (dagger B ψ) n m - dagger B (phi A ψ) n m =
      (A*conj B - B*conj A) * ψ n m := by
  simp only [phi,dagger,lower₁,lower₂,raise₁,raise₂,Nat.add_sub_cancel]
  have a := weight_sq (n+1)
  have b := weight_sq (m+1)
  push_cast at a b
  linear_combination A*conj B*ψ n m*a - B*conj A*ψ n m*b
    - A*conj B*twice₁ ψ n m + B*conj A*twice₂ ψ n m

theorem ccr_iff (A B : ℂ) : CCR A B ↔ A*conj B - B*conj A = I := by
  constructor
  · intro h
    simpa only [commutator,vacuum_state.2.1,mul_one] using h vacuum 0 0
  · intro h ψ n m
    rw [commutator,h]

theorem two_point (A B : ℂ) :
    expect (phi A) (dagger B) = A * conj B ∧
    expect (dagger A) (phi B) = A * conj B ∧
    expect (phi A) (phi B) = 0 ∧
    expect (dagger A) (dagger B) = 0 := by
  simp [expect,phi,dagger,lower₁,lower₂,raise₁,raise₂,weight,vacuum,basis]

/-- It suffices to impose the commutator on finite-particle vectors. -/
theorem ccr_finite (A B : ℂ) : CCR A B ↔
    ∀ (ψ : State), FiniteParticle ψ → ∀ n m : ℕ,
      phi A (dagger B ψ) n m - dagger B (phi A ψ) n m = I * ψ n m := by
  refine ⟨fun h ψ _ => h ψ,fun h => (ccr_iff A B).mpr ?_⟩
  simpa only [commutator,vacuum_state.2.1,mul_one] using h vacuum vacuum_state.1 0 0

/-- The occupation vacuum is the unique vector annihilated by both
lowering operators with the ground coefficient fixed to one. -/
theorem vacuum_unique {ψ : State} (h₀ : ψ 0 0 = 1) (h₁ : lower₁ ψ = 0) (h₂ : lower₂ ψ = 0) :
    ψ = vacuum := by
  have hn (n : ℕ) : weight (n+1) ≠ 0 :=
    ofReal_ne_zero.mpr (by positivity)
  funext n m
  cases n with
  | succ n =>
    have h := congrFun (congrFun h₁ n) m
    simp only [lower₁,Pi.zero_apply] at h
    simpa [vacuum,basis] using (mul_eq_zero.mp h).resolve_left (hn n)
  | zero =>
    cases m with
    | zero => exact h₀.trans vacuum_state.2.1.symm
    | succ m =>
      have h := congrFun (congrFun h₂ 0) m
      simp only [lower₂,Pi.zero_apply] at h
      simpa [vacuum,basis] using (mul_eq_zero.mp h).resolve_left (hn m)

end Clock.Oscillator
