module
public import MWZ.Quantization
public import MWZ.PhysicalLegs
public import MWZ.BackgroundSolution

/-! Consequences of the two variational problems with the same bare
parameters. No propagator or classical solution is supplied as data. -/
open Clock Clock.Bulk Clock.InIn Complex
@[expose] public noncomputable section
namespace MWZ
open FreeModes

theorem model_inputs (α Λ M2 c l : ℝ) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2) :
    let M := M2+(1-c)*l^2
    let m := Action.mu M2 c l
    Action.BackgroundSolution α Λ M2 c l ∧
    (∀ k : ℝ, 0 < k →
      Predictions k 0 (Light.u k) (Light.du k) ∧
      Predictions k M (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m)) ∧
    PhysicalLegsWith (fun k => Stationary k 0) (fun k => Stationary k M) m := by
  intro M m
  refine ⟨Action.background_solution α Λ M2 c l hΛ hm,
    fun k hk => quantization k M hk hm,?_⟩
  have e : Δ m * (3-Δ m) = (M:ℂ) := by
    rw [FreeModes.mass]
    simpa [m,M] using
      congrArg Complex.ofReal (Action.mu_sq hm)
  have a : (fun k => Stationary k 0) = (fun k => Normal k 0) := by
    funext k f v
    exact propext (stationary_iff (by simp))
  have b : (fun k => Stationary k M) = (fun k => Normal k (Δ m)) := by
    funext k f v
    exact propext (stationary_iff e)
  rw [a,b]
  exact physical_legs m (Action.mu_pos hm)

end MWZ
