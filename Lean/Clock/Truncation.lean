module
public import Clock.Ordering
public import Clock.Mixed
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

/-- Restore all positive orders of the regular mode at each hard vertex.
The leading term and the four integrals of the tail are on the decaying
ray. The common phase from tilting the power has been factored out. -/
def full (w y ρ : ℝ) (A B : ℂ) := value w A B 1 + omitted w y ρ A B
lemma two_error (w y ρ σ : ℝ) (A B C D : ℂ) (hy : 0 < |y|)
    (hρ : radius w y ρ < 1) (hσ : radius w y σ < 1) :
    let U := value w A B 1
    let V := value w C D 1
    let u := allowance w y ρ A B
    let v := allowance w y σ C D
    ‖full w y ρ A B*conj (full w y σ C D) - U*conj V‖ ≤ ‖U‖*v+u*‖V‖+u*v :=
  product_error (omitted_bound w y ρ A B hy hρ) (omitted_bound w y σ C D hy hσ)

/-- A bound for the resonant direct pair, combining both expansions.
The signal is in units of the common prefactor in (3.11). -/
def correctedPair (w y ρ σ L : ℝ) :=
  2*growth w*(cis (w*L)*full w y ρ (1/4) 0*conj (full w y σ (1/4) 0)).re
lemma pair_bound (w y ρ σ L : ℝ) (hy : 0 < |y|)
    (hρ : radius w y ρ < 1) (hσ : radius w y σ < 1) :
    let u := allowance w y ρ (1/4) 0
    let v := allowance w y σ (1/4) 0
    |correctedPair w y ρ σ L - leading w L| ≤
      2*growth w*(‖J w‖*v+u*‖J w‖+u*v) + Real.pi/4*tolerance w := by
  intro u v
  have e := two_error w y ρ σ (1/4) 0 (1/4) 0 hy hρ hσ
  dsimp only at e
  rw [leg_value,one_cpow,neg_one_mul,norm_neg,map_neg,neg_mul_neg,mul_conj] at e
  have hc : ‖cis (w*L)‖ = 1 := by
    rw [show cis (w*L) = Complex.exp (ix (w*L)) by
      apply Complex.ext <;> simp [ix,cis,-ofReal_mul],Complex.norm_exp]
    simp [ix]
  let P := full w y ρ (1/4) 0*conj (full w y σ (1/4) 0)
  have er : |(cis (w*L)*(P-↑(normSq (J w)))).re| ≤ ‖J w‖*v+u*‖J w‖+u*v := by
    apply (abs_re_le_norm _).trans
    rw [norm_mul,hc,one_mul]
    exact e
  have t := exact_scale w
  change growth w*normSq (J w) = _ at t
  have eq : correctedPair w y ρ σ L - leading w L =
      2*growth w*(cis (w*L)*(P-↑(normSq (J w)))).re +
      (leading w L*correction w-leading w L) := by
    rw [mul_sub,sub_re,mul_re _ (↑(normSq (J w))),ofReal_re,ofReal_im]
    unfold correctedPair leading P
    rw [mul_assoc (cis _), show (cis (w*L)).re = Real.cos (w*L) by rfl]
    linear_combination 2*Real.cos (w*L)*t
  rw [eq]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (direct_result w L).2
  have hg : 0 < 2*growth w := by unfold growth;positivity
  rw [abs_mul,abs_of_pos hg]
  exact mul_le_mul_of_nonneg_left er hg.le
end Clock.InIn
