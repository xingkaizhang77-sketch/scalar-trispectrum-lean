module
public import Clock.Frobenius
/-! Keep the time-ordered part separate. No smallness assumption on it.
For R≥1, η₁>η₂ means R x<y with x=−k₁₂η₁ and y=−k₃₄η₂. -/
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def sk (less greater P Q U V : ℂ) (later : Prop) [Decidable later] :=
  P*V*less + Q*U*greater -
  P*U*(if later then greater else less) -
  Q*V*(if later then less else greater)

lemma time_split (less greater P Q U V : ℂ) (later : Prop) [Decidable later] :
    sk less greater P Q U V later =
      less*(P*V-P*U)+greater*(Q*U-Q*V) +
      if later then (greater-less)*(Q*V-P*U) else 0 := by
  unfold sk
  split <;> ring

/-- The two local powers have interchanged coefficients. The two cross
terms coincide in both Wightman functions and cancel in the commutator. -/
lemma wightman (x X y Y Z : ℂ) (q : ℝ) (hZ : Z * conj Z = 1) :
    let a := (x+q*Z*X)*(conj y+q*conj Z*conj Y)
    let b := (q*x+Z*X)*(q*conj y+conj Z*conj Y)
    a = x*conj y+q^2*X*conj Y+q*Z*X*conj y+q*conj Z*x*conj Y ∧
    b = q^2*x*conj y+X*conj Y+q*Z*X*conj y+q*conj Z*x*conj Y ∧
    b-a = (1-(q:ℂ)^2)*(X*conj Y-x*conj y) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (q:ℂ)^2*X*conj Y*hZ
  · linear_combination X*conj Y*hZ
  · linear_combination (1-(q:ℂ)^2)*X*conj Y*hZ

/-- For each local frequency in the ordered triangle, substitute x=v*y/R.
The oscillating power of R cancels before the time integrations. -/
lemma triangle_phase (w R v y : ℝ) (hr : 0 < R) (hv : 0 < v) (hy : 0 < y) :
    cis (w*Real.log R)*cis (w*Real.log (v*y/R))*conj (cis (w*Real.log y)) =
      cis (w*Real.log v) := by
  have hc (a : ℝ) : cis a = Complex.exp (ix a) := by
    apply Complex.ext <;> simp [ix,cis]
  simp only [hc,← Complex.exp_conj,← Complex.exp_add,ix,map_mul,conj_I,conj_ofReal]
  rw [Real.log_div (by positivity) hr.ne',Real.log_mul hv.ne' hy.ne']
  push_cast
  congr 1
  ring

def wave (t : ℝ) := Complex.exp (-ix t)*leg (ix t)
lemma wave_error (t : ℝ) :
    ‖wave t - 1‖ ≤ 4*t^2 := by
  have he : ‖Complex.exp (-ix t)‖ = 1 := by simp [Complex.norm_exp,ix]
  have ht : ‖ix t‖^2 = t^2 := by simp [ix,sq_abs]
  have h : ‖Complex.exp (-ix t)*(1+ix t)-1‖ ≤ 3*t^2 := by
    by_cases hs : ‖ix t‖ ≤ 1
    · simpa only [ht] using Taylor (ix t) hs
    · apply (norm_sub_le _ _).trans
      rw [norm_mul,he,one_mul,norm_one]
      have := norm_add_le (1:ℂ) (ix t)
      rw [norm_one] at this
      nlinarith
  rw [show wave t-1 = (Complex.exp (-ix t)*(1+ix t)-1)+Complex.exp (-ix t)*((ix t)^2/4) by
    unfold wave leg;ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,he,norm_div,norm_pow,ht]
  norm_num
  nlinarith

/-- After the change of variables the h=1/R dependence of the
nonderivative ordered kernel is wave(h*v*y). Bound the error *after*
integration over both variables, given an integrable weighted envelope. -/
def ordered (W : ℝ × ℝ → ℂ) (h : ℝ) :=
  ∫ p : ℝ × ℝ, W p * wave (h*p.1*p.2)
def majorant (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := ‖W p‖*(p.1*p.2)^2

lemma ordered_error (W : ℝ × ℝ → ℂ) (h : ℝ) (hw : Integrable W)
    (hm : Integrable (majorant W)) :
    ‖ordered W h - ∫ p, W p‖ ≤ 4*h^2 * ∫ p, majorant W p := by
  let r := fun p : ℝ × ℝ => W p * (wave (h*p.1*p.2)-1)
  have hb : ∀ᵐ p, ‖r p‖ ≤ 4*h^2*majorant W p := by
    apply ae_of_all
    intro p
    unfold r majorant
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (wave_error _) (norm_nonneg _)).trans
    exact le_of_eq (by ring)
  have hi := hm.const_mul (4*h^2)
  have hr : Integrable r := by
    apply hi.mono' _ hb
    apply hw.aestronglyMeasurable.mul
    exact (show Continuous (fun p : ℝ × ℝ => wave (h*p.1*p.2)-1) by
      unfold wave leg ix;fun_prop).aestronglyMeasurable
  have e : ordered W h = (∫ p, W p) + ∫ p, r p := by
    rw [← integral_add hw hr]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    unfold r
    ring
  rw [e,add_sub_cancel_left,← integral_const_mul]
  exact norm_integral_le_of_norm_le hi hb
end Clock.InIn
