module
public import Clock.Soft

/-! Integrated late-time expansion on the decaying ray. After extracting
the power u^(±iμ), the regular Bessel factor starts with 1. The recurrence
below includes the two powers of ρ per step. The tail starts at n+1. -/
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def step (y ρ : ℝ) (k : ℕ) : ℂ := (ρ:ℂ)^2/(4*k*(k+ix y))
def b (y ρ : ℝ) : ℕ → ℂ
  | 0 => step y ρ 1
  | n+1 => b y ρ n * step y ρ (n+2)
def radius (w y ρ : ℝ) := ρ^2*(2+w^2/(4*|y|))
def shift (a : ℂ) (n : ℕ) := a+2*n
def correctionTerm (a : ℂ) (y ρ : ℝ) (n : ℕ) (x : ℝ) :=
  b y ρ n * M (shift a n) 1 x

lemma step_bound (a : ℂ) (ha : 0 < a.re) (hu : a.re ≤ 7/2)
    (y ρ : ℝ) (hy : 0 < |y|) (n : ℕ) :
    ‖step y ρ (n+2)‖*‖shift a n+1‖*‖shift a n‖ ≤ radius a.im y ρ := by
  let k : ℝ := n+2
  let D := ‖(k:ℂ)+ix y‖
  have hk : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : k ≤ D := by simpa [D,ix] using re_le_norm ((k:ℂ)+ix y)
  have hd' : |y| ≤ D := by simpa [D,ix] using abs_im_le_norm ((k:ℂ)+ix y)
  have hp := hy.trans_le hd'
  have hk' : 0 < k := by linarith
  have e : ‖shift a n+1‖*‖shift a n‖ ≤ 8*k^2+a.im^2 := by
    have h1 : ‖shift a n+1‖^2 ≤ 8*k^2+a.im^2 := by
      simp [Complex.sq_norm,normSq_apply,shift,k]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ‖shift a n‖^2 ≤ 8*k^2+a.im^2 := by
      simp [Complex.sq_norm,normSq_apply,shift,k]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [sq_nonneg (‖shift a n+1‖-‖shift a n‖)]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans
  have eq : ‖step y ρ (n+2)‖ = ρ^2/(4*k*D) := by
    unfold step
    rw [norm_div,norm_mul,norm_mul,norm_pow, norm_real,Real.norm_eq_abs,sq_abs]
    rw [show ((↑(n+2:ℕ)):ℂ) = ↑k by simp [k],norm_real,Real.norm_eq_abs,abs_of_pos hk'];norm_num [D]
  rw [eq,radius,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
  rw [add_div]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity : 0 < 4*k*D)]
    nlinarith
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith

lemma major {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, f (n+1) ≤ r*f n) (n : ℕ) : f n ≤ r^n*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (h n).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr

lemma gammas (a : ℂ) (ha : 0 < a.re) (hu : a.re ≤ 7/2)
    (y ρ : ℝ) (hy : 0 < |y|) (n : ℕ) :
    ‖b y ρ (n+1)*Gamma (shift a (n+1))‖ ≤
      radius a.im y ρ * ‖b y ρ n*Gamma (shift a n)‖ := by
  have hs : 0 < (shift a n).re := by simp [shift]; positivity
  have hn : shift a n ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hs.ne')
  have hn' : shift a n+1 ≠ 0 := ne_of_apply_ne Complex.re (by simp; linarith)
  rw [show shift a (n+1) = shift a n+1+1 by unfold shift; push_cast;ring,
    Gamma_add_one _ hn',Gamma_add_one _ hn,b]
  simp only [norm_mul]
  convert mul_le_mul_of_nonneg_right (step_bound a ha hu y ρ hy n)
    (mul_nonneg (norm_nonneg (b y ρ n)) (norm_nonneg (Gamma (shift a n)))) using 1
  ring

def tail (a : ℂ) (y ρ : ℝ) := ∫ x in Ioi (0:ℝ), ∑' n, correctionTerm a y ρ n x
def budget (a : ℂ) (y ρ : ℝ) :=
  (1-radius a.im y ρ)⁻¹*(ρ^2/(4*|y|)*‖Gamma a‖)

lemma mass (a : ℂ) (ha : 0 < a.re) (y ρ : ℝ) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), ‖correctionTerm a y ρ n x‖) =
      ‖b y ρ n*Gamma (shift (a.re:ℂ) n)‖ := by
  have h : 0 < a.re+2*n := by positivity
  rw [show shift (a.re:ℂ) n = ↑(a.re+2*n:ℝ) by simp [shift],
    norm_mul,Gamma_ofReal,norm_real,Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos h),
    Real.Gamma_eq_integral h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp [correctionTerm,M,shift,norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),Complex.norm_exp,
    mul_comm]

lemma integrated_tail (a : ℂ) (ha : 0 < a.re) (hu : a.re ≤ 7/2) (y ρ : ℝ)
    (hy : 0 < |y|) (hr : radius a.im y ρ < 1) :
    HasSum (fun n => b y ρ n*Gamma (shift a n)) (tail a y ρ) ∧
    ‖tail a y ρ‖ ≤ budget a y ρ := by
  have hs (z : ℂ) (hz : 0 < z.re) (hz' : z.re ≤ 7/2) (ht : radius z.im y ρ < 1) :
      Summable (fun n => ‖b y ρ n*Gamma (shift z n)‖) := by
    have hp : 0 ≤ radius z.im y ρ := by unfold radius; positivity
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (major hp (gammas z hz hz' y ρ hy))
      ((summable_geometric_of_lt_one hp ht).mul_right _)
  have h₀ : radius (a.re:ℂ).im y ρ < 1 := by
    apply lt_of_le_of_lt _ hr
    unfold radius
    rw [ofReal_im,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have hsum : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖correctionTerm a y ρ n x‖) := by
    simp only [mass a ha]
    exact hs _ ha hu h₀
  have ht (n : ℕ) : 0 < (shift a n).re := by simp [shift];positivity
  have hi (n : ℕ) : IntegrableOn (correctionTerm a y ρ n) (Ioi 0) :=
    (Mint (ht n) (by simp : 0 < (1:ℂ).re)).const_mul _
  have he : HasSum (fun n => b y ρ n*Gamma (shift a n)) (tail a y ρ) := by
    convert hasSum_integral_of_summable_integral_norm hi hsum using 1
    funext n
    unfold correctionTerm
    rw [integral_const_mul,← ray,laplace (ht n) (by simp),one_cpow,one_mul]
    rfl
  refine ⟨he,?_⟩
  have hp : 0 ≤ radius a.im y ρ := by unfold radius; positivity
  have g := summable_geometric_of_lt_one hp hr
  have hn := hs a ha hu hr
  rw [← he.tsum_eq]
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum (major hp (gammas a ha hu y ρ hy)) (g.mul_right _)).trans
  rw [tsum_mul_right,tsum_geometric_of_lt_one hp hr,budget,show shift a 0 = a by simp [shift],
    norm_mul]
  have h : |y| ≤ ‖(1:ℂ)+ix y‖ := by simpa [ix] using abs_im_le_norm ((1:ℂ)+ix y)
  have hb : ‖b y ρ 0‖ ≤ ρ^2/(4*|y|) := by
    rw [b,step,norm_div,norm_pow,norm_real,Real.norm_eq_abs,sq_abs]
    norm_num
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (inv_nonneg.mpr (sub_nonneg.mpr hr.le))

/-- Regular part after extracting the two indicial roots. The normalization
here is on the decaying ray, so the recurrence has a positive sign. -/
def mode (y ρ x : ℝ) : ℂ := 1+(x:ℂ)^2*∑' n, b y ρ n*(x:ℂ)^(2*n : ℕ)
lemma tail_eq (a : ℂ) (y ρ : ℝ) :
    (∫ x in Ioi (0:ℝ), M (a-2) 1 x * (mode y ρ x-1)) = tail a y ρ := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hn := ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
  dsimp only
  unfold mode
  rw [add_sub_cancel_left,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold correctionTerm M shift
  rw [show a+2*n-1 = (a-2-1)+2+↑(2*n:ℕ) by push_cast;ring,cpow_add _ _ hn,cpow_add _ _ hn,
    cpow_natCast,cpow_ofNat]
  ring

def omitted (w y ρ : ℝ) (A B : ℂ) :=
  let a := s w+2
  tail a y ρ + tail (a+1) y ρ + A*tail (a+2) y ρ + B*tail (a+3) y ρ

def allowance (w y ρ : ℝ) (A B : ℂ) :=
  let a := s w+2
  budget a y ρ + budget (a+1) y ρ + ‖A‖*budget (a+2) y ρ + ‖B‖*budget (a+3) y ρ

lemma omitted_bound (w y ρ : ℝ) (A B : ℂ) (hy : 0 < |y|) (hr : radius w y ρ < 1) :
    ‖omitted w y ρ A B‖ ≤ allowance w y ρ A B := by
  have e (z : ℂ) (ha : 0 < z.re) (hb : z.re ≤ 7/2) (hi : z.im=w) :=
    (integrated_tail z ha hb y ρ hy (by rwa [hi])).2
  unfold omitted allowance
  dsimp
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      apply add_le_add <;> apply e <;> norm_num [s,ix]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply e <;> norm_num [s,ix]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply e <;> norm_num [s,ix]

lemma product_error {a b x y : ℂ} {u v : ℝ} (ha : ‖x‖ ≤ u) (hb : ‖y‖ ≤ v) :
    ‖(a+x)*conj (b+y) - a*conj b‖ ≤ ‖a‖*v + u*‖b‖ + u*v := by
  rw [map_add,show (a+x)*(conj b+conj y)-a*conj b =
    a*conj y+x*conj b+x*conj y by ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_conj]
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
end Clock.InIn
