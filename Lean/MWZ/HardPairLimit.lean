module
public import MWZ.WindowDiagrams

/-! Physical momentum conservation and the equal-leg approximation. -/
open Clock Filter Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window

lemma mag_square (p : Vec) : mag p ^ 2 = scalar p p :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_self_nonneg (p i)))

lemma mag_flip (p : Vec) : mag (-p) = mag p := by simp [mag,scalar]

theorem soft_gap (p q : Vec) : |mag p - mag q| ≤ mag (p + q) := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  simp only [sq] at b
  have c : -scalar p q ≤ mag p * mag q := by
    have x : 0 ≤ mag p * mag q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have y : (-scalar p q)^2 ≤ (mag p * mag q)^2 := by
      rw [neg_sq,mul_pow,mag_square,mag_square]
      simpa [sq,scalar] using b
    nlinarith
  have d : scalar (p+q) (p+q) = scalar p p + scalar q q + 2*scalar p q := by
    simp only [scalar, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, d, ← mag_square, ← mag_square]
  nlinarith

/-- The two single-leg errors need only be linear. The coefficient
of the quadratic term in the external polynomial has no linear error. -/
def pairRatio (p q : Vec) := mag p * mag q / (mag p + mag q)^2
theorem pair_bound (p q : Vec) (h : 0 < mag p + mag q) :
    |mag p - (mag p + mag q)/2| ≤ mag (p+q)/2 ∧
    |mag q - (mag p + mag q)/2| ≤ mag (p+q)/2 ∧
    1/4 - pairRatio p q = ((mag p - mag q)/(mag p + mag q))^2/4 ∧
    |pairRatio p q - 1/4| ≤ (mag (p+q)/(mag p + mag q))^2/4 := by
  have g := soft_gap p q
  have t : 1/4 - pairRatio p q = ((mag p - mag q)/(mag p + mag q))^2/4 := by
    unfold pairRatio; field_simp; ring
  refine ⟨?_,?_,t,?_⟩
  · rw [show mag p - (mag p + mag q)/2 = (mag p - mag q)/2 by ring, abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  · rw [show mag q - (mag p + mag q)/2 = -(mag p - mag q)/2 by ring, abs_div,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  · rw [abs_sub_comm,t,abs_of_nonneg (by positivity),div_pow,div_pow,← sq_abs]
    gcongr

theorem both_pairs (k : Mom) (hc : k 0 + k 1 + (k 2 + k 3) = 0) :
    |mag (k 0) - mag (k 1)| ≤ mag (k 0+k 1) ∧
    |mag (k 2) - mag (k 3)| ≤ mag (k 0+k 1) := by
  have e := eq_neg_of_add_eq_zero_left hc
  exact ⟨soft_gap _ _,by rw [e,mag_flip]; exact soft_gap _ _⟩

def pairPolynomial (p q : Vec) (z : ℂ) := 1 + z + ↑(pairRatio p q) * z^2

theorem polynomial_error (p q : Vec) (z : ℂ) (h : 0 < mag p + mag q) :
    ‖pairPolynomial p q z - InIn.leg z‖ ≤
       (mag (p+q)/(mag p + mag q))^2/4 * ‖z‖^2 := by
  have e : pairPolynomial p q z - InIn.leg z = ((pairRatio p q - 1/4 : ℝ) : ℂ) * z^2 := by
    unfold pairPolynomial InIn.leg
    push_cast
    ring
  rw [e,norm_mul,Complex.norm_real, Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_right (pair_bound p q h).2.2.2 (sq_nonneg _)

theorem pair_limit {ι : Type*} {f : Filter ι} (p q : ι → Vec)
    (hp : ∀ᶠ i in f, 0 < mag (p i) + mag (q i))
    (hs : Tendsto (fun i => mag (p i + q i)/(mag (p i)+mag (q i))) f (𝓝 0)) (z : ℂ) :
    Tendsto (fun i => pairPolynomial (p i) (q i) z) f (𝓝 (InIn.leg z)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hp.mono fun i h => polynomial_error _ _ z h)
  simpa using ((hs.pow 2).div_const 4).mul_const (‖z‖^2)

end MWZ.Window
