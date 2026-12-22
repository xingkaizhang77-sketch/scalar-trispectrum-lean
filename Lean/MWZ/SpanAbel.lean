module
public import MWZ.SpanGrowth
/-! The survival weight for a single averaged initial surface, evaluated
at the earliest vertex in the later half. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split
variable {n : ℕ} {b e : ℝ} {F : Times n → ℂ}

def damp (e : ℝ) (G : Weight n) : Weight n := fun a t => damping e ‖t‖ * G a t
lemma reg (w : Cutoffs) (G : Weight n) (r : Order.acceptable w G) (e : ℝ) :
    Order.acceptable w (damp e G) := by
  intro u
  have g : Continuous (fun y : Times n => damping e ‖y‖) := by unfold damping;fun_prop
  exact g.continuousOn.mul (r u)

lemma exp_bound (he : 0<e) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(e*t)) * (1+t)^d ≤ C := by
  refine ⟨(Nat.factorial d : ℝ)*Real.exp e/e^d,by positivity,fun t ht => ?_⟩
  have u := (div_le_iff₀ (show (0:ℝ) < Nat.factorial d by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (show 0 ≤ e*(1+t) by positivity) d)
  rw [mul_pow,show e*(1+t) = e+e*t by ring,Real.exp_add] at u
  rw [Real.exp_neg,le_div_iff₀ (by positivity)]
  calc _ = (Real.exp (e*t))⁻¹ * (e^d*(1+t)^d) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by
         have := Real.exp_pos (e*t)
         field_simp)

lemma survivor (he : 0<e) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Times n, ‖damping e ‖y‖‖ * rad y ^ d ≤ C := by
  obtain ⟨C,c,v⟩ := exp_bound he (d+1)
  refine ⟨(1+e)*C,by positivity,fun y => ?_⟩
  have t := norm_nonneg y
  rw [damping,norm_mul,norm_exp,mul_re,neg_re,ofReal_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_mul]
  have g := norm_add_le (1:ℂ) ((e:ℂ)*(‖y‖:ℂ))
  rw [norm_one,norm_mul,norm_real,norm_real,Real.norm_of_nonneg he.le,Real.norm_of_nonneg t] at g
  have k := g.trans (show 1+e*‖y‖ ≤ (1+e)*(1+‖y‖) by nlinarith)
  have z := pos y
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (Real.exp_pos _).le) (show 0 ≤ rad y ^ d by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (v _ t) (by positivity : 0 ≤ 1+e))
  unfold rad
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma dominate (he : 0<e) (u : Growth b F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ region b n,
       ‖damping e ‖y‖ * F y‖ * rad y ^ 2 ≤ C := by
  obtain ⟨D,d,l,v⟩ := u
  obtain ⟨C,c,j⟩ := survivor (n := n) he (d+2)
  refine ⟨D*C,by positivity,fun y hy => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (v _ hy)
    (norm_nonneg _)) (sq_nonneg _)).trans
  exact le_trans (le_of_eq (by rw [pow_add];ring)) (mul_le_mul_of_nonneg_left (j y) l)
end MWZ.Span
