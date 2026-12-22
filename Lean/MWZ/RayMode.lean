module
public import MWZ.RayData
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The cost of the growing frequency is at most exp(k R |y|). Its partner is bounded without an exponential cost. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane Clock.BD.Schlafli

variable {m k x y : ℝ}
lemma out_bound (hm : m ≠ 0) :
    ∃ A : ℝ, 0≤A ∧ ∀ {k : ℝ}, 0<k → ∀ x y : ℝ, 0<y → y<Real.pi →
      ‖LogPlane.pos k m (point x y)‖ ≤ A * radiusPower x := by
  obtain ⟨a,h⟩ := small_bound m
  obtain ⟨b,j⟩ := large_bound m hm
  refine ⟨‖BD.Schlafli.factor‖*(|a|+|b|),by positivity,fun {k} hk x y hy hp => ?_⟩
  let z := argZ k (point x y)
  have p : 0<z.re := positive hk hy hp x
  have n : z ≠ 0 := ne_of_apply_ne re (by simpa only [zero_re] using p.ne')
  have q : ‖continuation m z‖ ≤ |a|+|b| := by
    rcases le_total ‖z‖ 1 with l|l
    · exact (h z p.le n l).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have u : 1 ≤ Real.sqrt (2*‖z‖) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ 2*‖z‖ by linarith)
    exact (le_mul_of_one_le_left (norm_nonneg _) u).trans ((j z p (by linarith)).trans
      ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg _))))
  have r : (3/2 * point x y).re = 3/2*x := by simp [mul_re,point]
  rw [agree hk hm x hy.le hp,powerZ,norm_mul,norm_mul,norm_exp,r,mul_comm _ (radiusPower x),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left q (by positivity)

def profile (k m A : ℝ) : Prop := ∀ x y : ℝ, |y|≤1 →
  ‖LogPlane.pos k m (point x y)‖ ≤ A * radiusPower x * Real.exp (k * (Real.exp x*|y|)) ∧
  (0≤y → y<Real.pi → ‖LogPlane.pos k m (point x y)‖ ≤ A * radiusPower x)

theorem uniform (hm : m≠0) :
    ∃ A : ℝ, 0≤A ∧ ∀ {k : ℝ}, 0<k → profile k m A := by
  obtain ⟨B,b,u⟩ := real_both hm
  obtain ⟨C,c,h⟩ := out_bound hm
  let r := 4+‖Δ m*(3-Δ m)‖
  let A := B*Real.exp r + C
  have a : 0≤A := by unfold A;positivity
  refine ⟨A,a,fun {k} hk x y hy => ?_⟩
  have d : ‖LogPlane.pos k m (point x y)‖ ≤ A * radiusPower x * Real.exp (k * (Real.exp x*|y|)) := by
    apply (growth (BD.Schlafli.free hk hm) hk x y).trans
    have v : |y| * rateK m (1+k*Real.exp x) ≤ r+k*(Real.exp x*|y|) := by
      have e : 0≤r := by unfold r;positivity
      have f := mul_le_of_le_one_left e hy
      unfold r at f ⊢
      unfold rateK
      linarith
    apply (mul_le_mul (u hk x) (Real.exp_le_exp.mpr v) (Real.exp_pos _).le
      (mul_nonneg b (Real.exp_pos _).le)).trans
    rw [Real.exp_add,← mul_assoc,mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right c) (Real.exp_pos _).le) (Real.exp_pos _).le
  refine ⟨d,fun t g => ?_⟩
  rcases t.eq_or_lt with v|v
  · subst y; simpa using d
  exact (h hk x y v g).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg b (Real.exp_pos _).le)) (Real.exp_pos _).le)

def good (a : Bool) := if a then neg else LogPlane.pos
def bad (a : Bool) := if a then LogPlane.pos else neg
def onRay (a : Bool) (x y : ℝ) := if a then point x (-y) else point x y

lemma modes (hk : 0<k) (hm : m≠0) {A : ℝ} (h : profile k m A)
    (a : Bool) (x : ℝ) (hy : 0≤y) (u : y≤1) (p : y<Real.pi) :
    ‖good a k m (onRay a x y)‖ ≤ A * radiusPower x ∧
    ‖bad a k m (onRay a x y)‖ ≤ A * radiusPower x * Real.exp (k * (Real.exp x*y)) := by
  have n (y : ℝ) : ‖neg k m (point x y)‖ = ‖LogPlane.pos k m (point x (-y))‖ := by
    rw [reflect hk hm,norm_conj];simp [point]
  have l := (h x y (by rwa [abs_of_nonneg hy])).2 hy p
  have r := (h x (-y) (by rwa [abs_neg,abs_of_nonneg hy])).1
  rw [abs_neg,abs_of_nonneg hy] at r
  cases a <;> simp only [onRay,good,bad,ite_true,Bool.false_eq_true,ite_false,n,neg_neg] <;> exact ⟨l,r⟩
end MWZ.Ray
