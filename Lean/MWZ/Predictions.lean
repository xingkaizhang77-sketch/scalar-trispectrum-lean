module
public import MWZ.Principles
public import MWZ.ExternalPower
public import MWZ.FullProjection
public import Clock.FiniteMatch

/-! Physical external powers on the three projected trees. The light
modes are free variables of the variational problem. The soft mixing in
the last two channels already includes its own external contraction.
The choice of projected contractions is explicit in the three inputs. -/
open Clock Clock.Paper Clock.InIn
@[expose] public noncomputable section
namespace MWZ.Projected
open FreeModes

def collapsed (f : ℝ → Wave) (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) : Reg :=
  let K := k₁+k₂
  let L := k₃+k₄
  let A := (α/Λ^2)^2 * power (f k₁) * power (f k₂) * power (f k₃) * power (f k₄) *
    (K*L)^(3/2:ℝ)
  fun e a => (A:ℂ) * FiniteCollapsed.trees α c l m (min K L) (max K L) ks e a

def single (f : ℝ → Wave) (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : Reg :=
  let K := k₁+k₂+k₃
  let P := K/k₄
  let G := fun j => finiteSingleBranch α c l m j (k₁/K) (k₂/K) (k₃/K) P
  orientations (2*(α/Λ^3)*(α/Λ)*power (f k₁)*power (f k₂)*power (f k₃)*
    ((P*(k₁/K))*(P*(k₂/K))*(P*(k₃/K)))) fun e a => G m e a + G (-m) e a

def squeezed (f : ℝ → Wave) (α Λ c l m k₁ k₂ k₃ : ℝ) : Reg :=
  let p := (k₁+k₂)/k₃
  let G := fun j => finitePairBranch α c l m j p
  orientations (2*(α/Λ^2)*(α/Λ)*power (f k₁)*power (f k₂)*p^3)
    fun e a => G m e a + G (-m) e a

def Values (f : ℝ → Wave) (α Λ c l m : ℝ) : Prop :=
  (∀ k₁ k₂ k₃ k₄ ks : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ → 0 < k₄ → 0 < ks →
    Evaluates (collapsed f α Λ c l m k₁ k₂ k₃ k₄ ks)
      (TeX.collapsedFinite α Λ c l m k₁ k₂ k₃ k₄ ks)) ∧
  (∀ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ → 0 < k₄ →
    let K := k₁+k₂+k₃
    2*(k₁/K)<1 → 2*(k₂/K)<1 → 2*(k₃/K)<1 →
    Evaluates (single f α Λ c l m k₁ k₂ k₃ k₄)
      (TeX.singleFinite α Λ c l m k₁ k₂ k₃ k₄)) ∧
  (∀ k₁ k₂ k₃ : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ →
    Evaluates (squeezed f α Λ c l m k₁ k₂ k₃)
      (TeX.squeezedFinite α Λ c l m k₁ k₂ k₃))

/-- The initial conditions are realizable. Every solution gives the
same three predictions. No incoming complex amplitude is prescribed. -/
theorem finite (α Λ M2 c l : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l)
    (hM : 9/4 < M2+(1-c)*l^2) :
    let m := Action.mu M2 c l
    (∃ f v : ℝ → Wave, ∀ k : ℝ, 0 < k → Stationary k 0 (f k) (v k)) ∧
    ∀ f v : ℝ → Wave, (∀ k : ℝ, 0 < k → Stationary k 0 (f k) (v k)) →
      Values f α Λ c l m := by
  intro m
  obtain ⟨b,p,_⟩ := model_inputs α Λ M2 c l hΛ hM
  have hm : 0 < m := b.1
  refine ⟨⟨Light.u,Light.du,fun k hk => (p k hk).1.1⟩,?_⟩
  intro f v h
  have leg (k : ℝ) (hk : 0 < k) := power_eq hk (h k hk)
  refine ⟨?_,?_,?_⟩
  · intro i j k q s hi hj hk hq hs
    simp only [collapsed,leg i hi,leg j hj,leg k hk,leg q hq,← FiniteMatch.collapsed_eq]
    exact FiniteCollapsed.finite α Λ c l m i j k q s ha hΛ hl hm hi hj hk hq hs
  · intro i j k q hi hj hk hq K a b d
    simp only [single,leg i hi,leg j hj,leg k hk,← FiniteMatch.single_eq]
    exact single_quadrature ha hΛ hl hm hi hj hk hq a b d
  · intro i j k hi hj hk
    simp only [squeezed,leg i hi,leg j hj,← FiniteMatch.squeezed_eq α]
    exact finitePair_eval ha hΛ hl hm hi hj hk

end MWZ.Projected
