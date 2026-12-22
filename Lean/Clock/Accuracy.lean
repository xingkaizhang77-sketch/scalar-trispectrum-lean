module
public import Clock.ContourSum

/-! Finite-frequency errors after integration. The denominator is the
leading envelope, so these bounds also apply at zeros of the oscillation. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn
def correction (w : ℝ) := (1+4/(w^2+9/4))/(1+decay w^2)
def tolerance (w : ℝ) := 4/(w^2+9/4)+decay w^2
lemma exact_scale (w : ℝ) : scaled w = Real.pi/8*correction w := by
  have hn : 0 < w^2+9/4 := by positivity
  apply mul_left_cancel₀ (show (1+decay w^2) ≠ 0 by positivity)
  rw [scaling,ratio,correction]
  field_simp
  ring

lemma error_bound (w : ℝ) : |correction w-1| ≤ tolerance w := by
  let a := 4/(w^2+9/4)
  let b := decay w^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sq_nonneg _
  change |(1+a)/(1+b)-1| ≤ a+b
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < 1+b)]
    nlinarith
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 1+b)]
    nlinarith

/-- (3.11) plus the conjugate orientation. The global prefactor is
α²(k₁₂k₃₄)^(3/2)/(32μΛ⁴∏kᵢ³); L=log R. -/
def directPair (w L : ℝ) := resonant ⟨w,1,0⟩ L
def leading (w L : ℝ) := Real.pi/4*Real.cos (w*L)
lemma direct_result (w L : ℝ) :
    Evaluates (directPair w L) (↑(leading w L*correction w):ℂ) ∧
    |leading w L*correction w-leading w L| ≤ Real.pi/4*tolerance w := by
  constructor
  · have h := pair ⟨w,1,0⟩ L
    simp only [End.coeff,zero_mul,add_zero,one_mul] at h
    convert h using 1 <;> try rfl
    unfold leading
    have s := exact_scale w
    unfold scaled at s
    exact_mod_cast (show Real.pi/4*Real.cos (w*L)*correction w =
      2*Real.exp (Real.pi*w)*normSq (J w)*Real.cos (w*L) by
      linear_combination -2*Real.cos (w*L)*s)
  · rw [← mul_sub_one,abs_mul]
    have h : |leading w L| ≤ Real.pi/4 := by
      rw [leading,abs_mul,abs_of_pos (by positivity : 0 < Real.pi/4)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    exact mul_le_mul h (error_bound w) (abs_nonneg _) (by positivity)

def origPair (α c l m L : ℝ) :=
  resonant ⟨l-m,0,2*c*(conj (χ α l m)/α)⟩ L
def origWeight (c l m : ℝ) := c^2*((l-m)^2+9/4)/((l+m)^2+9/4)
lemma orig_exact (α c l m L : ℝ) (ha : α ≠ 0) :
    Evaluates (origPair α c l m L)
      (↑(leading (l-m) L*correction (l-m)*origWeight c l m):ℂ) := by
  let p : End := ⟨l-m,0,2*c*(conj (χ α l m)/α)⟩
  have e : normSq (conj (χ α l m)/α) =
      1/(((l-m)^2+9/4)*((l+m)^2+9/4)) := by
    rw [normSq_div,normSq_conj,χ,normSq_div,normSq_ofReal]
    have u : normSq ((m:ℂ)^2+9/4-l^2+3*ix l) =
        ((l-m)^2+9/4)*((l+m)^2+9/4) := by
      norm_num [normSq_apply,ix,← ofReal_pow]
      ring
    rw [u]
    have : 0 < (l-m)^2+9/4 := by positivity
    have : 0 < (l+m)^2+9/4 := by positivity
    field_simp
  have n : normSq p.coeff = origWeight c l m * normSq (J (l-m)) := by
    have hf : factor (l-m) = ↑(((l-m)^2+9/4)/2:ℝ) := by unfold factor;push_cast;rfl
    simp only [p,End.coeff,zero_add,normSq_mul,hf,normSq_ofReal,e,origWeight]
    norm_num
    field_simp
    ring_nf; simp
  have t := pair p L
  rw [n] at t
  convert t using 1 <;> try rfl
  change (↑(_ * _ * _ : ℝ) : ℂ) = ↑(2*Real.exp (Real.pi*(l-m))*
    (origWeight c l m*normSq (J (l-m)))*Real.cos ((l-m)*L) : ℝ)
  congr 1
  have h := exact_scale (l-m)
  unfold scaled at h
  unfold leading
  linear_combination -2*Real.cos ((l-m)*L)*origWeight c l m*h

lemma orig_error (c l m : ℝ) (hm : 0 < m) (hl : m < l) :
    |correction (l-m)*origWeight c l m - original (1-c) l m ^ 2| ≤
      c^2*(tolerance (l-m)+(9/4)/(l+m)^2) := by
  have hp : 0 < l+m := by linarith
  have h : origWeight c l m ≤ c^2 := by
    unfold origWeight
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith
  have g : 0 ≤ origWeight c l m := by unfold origWeight; positivity
  have r : |origWeight c l m-original (1-c) l m^2| ≤ c^2*((9/4)/(l+m)^2) := by
    unfold origWeight original
    rw [abs_le]
    have hq : (l-m)^2 ≤ (l+m)^2 := by nlinarith
    constructor <;> field_simp <;> nlinarith [sq_nonneg (l-m),sq_nonneg (l+m)]
  rw [show correction (l-m)*origWeight c l m - original (1-c) l m^2 =
    origWeight c l m*(correction (l-m)-1)+(origWeight c l m-original (1-c) l m^2) by ring,
    mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg g]
  exact add_le_add (mul_le_mul h (error_bound _) (abs_nonneg _) (sq_nonneg _)) r
end Clock.InIn
