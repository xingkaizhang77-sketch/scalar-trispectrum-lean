module
public import MWZ.TiltTotal
/-! Actual separate Abel averages at the two ends of the exchanged line.
Within each end, both the ordinary and mixing vertices use the same
past cutoff. Its survival factor depends on their maximum. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Exchange
open MWZ.Window MWZ.Window.Late MWZ.Tilt
variable {n : ℕ} {s e A : ℝ} {p : Model}

structure Ends (n : ℕ) where
  left : Times n → ℝ
  right : Times n → ℝ
  lc : Continuous left
  rc : Continuous right
  lp : ∀ t, 0 ≤ left t
  rp : ∀ t, 0 ≤ right t
  covers : ∀ t, ‖t‖ ≤ left t + right t

def pair : Ends 2 where
  left t := ‖t 0‖
  right t := ‖t 1‖
  lc := by fun_prop
  rc := by fun_prop
  lp _ := norm_nonneg _
  rp _ := norm_nonneg _
  covers t := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)

def triple : Ends 3 where
  left t := ‖t 0‖
  right t := max ‖t 1‖ ‖t 2‖
  lc := by fun_prop
  rc := by fun_prop
  lp _ := norm_nonneg _
  rp _ := (norm_nonneg _).trans (le_max_left _ _)
  covers t := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact le_add_of_nonneg_right ((norm_nonneg _).trans (le_max_left _ _))
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

def quad : Ends 4 where
  left t := max ‖t 0‖ ‖t 2‖
  right t := max ‖t 1‖ ‖t 3‖
  lc := by fun_prop
  rc := by fun_prop
  lp _ := (norm_nonneg _).trans (le_max_left _ _)
  rp _ := (norm_nonneg _).trans (le_max_left _ _)
  covers t := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have l := le_add_of_nonneg_right (a := max ‖t 0‖ ‖t 2‖)
      ((norm_nonneg _).trans (le_max_left ‖t 1‖ ‖t 3‖))
    have r := le_add_of_nonneg_left (a := max ‖t 1‖ ‖t 3‖)
      ((norm_nonneg _).trans (le_max_left ‖t 0‖ ‖t 2‖))
    fin_cases i
    · exact (le_max_left _ _).trans l
    · exact (le_max_left _ _).trans r
    · exact (le_max_right _ _).trans l
    · exact (le_max_right _ _).trans r

def survival (S : Ends n) (e : ℝ) (t : Times n) :=
  damping e (S.left t) * damping e (S.right t)

def switched (S : Ends n) (e : ℝ) (G : Split.Weight n) : Split.Weight n :=
  fun a t => survival S e t * G a t

lemma decay {x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) :
    ‖damping e x‖ ≤ 2 * Real.exp (-(e*x/2)) := by
  have a : damping e x = ↑(Real.exp (-(e*x)) * (1 + e*x)) := by
    simp [damping,ofReal_exp,neg_mul]
  rw [a,norm_real,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-(e*x)) * (2 * Real.exp (e*x/2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.add_one_le_exp (e*x/2)]
    _ = _ := by rw [mul_left_comm,← Real.exp_add];congr 2;ring

lemma product_bound (S : Ends n) (he : 0 ≤ e) (t : Times n) :
    ‖survival S e t‖ ≤ 4 * Real.exp (-((e/2) * ‖t‖)) := by
  rw [survival,norm_mul]
  apply (mul_le_mul (decay he (S.lp t)) (decay he (S.rp t))
    (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add,show (2:ℝ)*2=4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (S.covers t) he]

lemma bound {C : ℝ → ℝ} {d : ℕ} (g : Degree d C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ n : ℕ, ∀ S : Ends n, ∀ t : Times n,
      ‖survival S e t‖ * C (Span.rad t) ≤ D / e^d := by
  obtain ⟨A,a,f⟩ := g
  obtain ⟨B,b,k⟩ := Span.exp_bound (show 0 < (1:ℝ)/2 by norm_num) d
  refine ⟨4*A*B,by positivity,fun e he h n S t => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have l := k (e*‖t‖) (by positivity)
  rw [show (1:ℝ)/2*(e*‖t‖) = e/2*‖t‖ by ring] at l
  have j : e*Span.rad t ≤ 1 + e*‖t‖ := by
    rw [Span.rad,mul_add,mul_one]
    exact add_le_add h le_rfl
  have u := (le_abs_self _).trans (f _ (Span.big t))
  have y := Span.pos t
  calc
    _ ≤ ‖survival S e t‖ * (A*Span.rad t ^ d) * e^d := by gcongr
    _ ≤ 4 * Real.exp (-(e/2*‖t‖)) * (A*Span.rad t ^ d) * e^d := by
      gcongr; exact product_bound S he.le t
    _ = 4*A * (Real.exp (-(e/2*‖t‖)) * (e*Span.rad t)^d) := by rw [mul_pow];ring
    _ ≤ 4*A * (Real.exp (-(e/2*‖t‖)) * (1+e*‖t‖)^d) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
end MWZ.Exchange
