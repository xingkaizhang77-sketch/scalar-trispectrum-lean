module
public import Clock.Leading
public import Mathlib.Analysis.SpecialFunctions.Sqrt

open Real
@[expose] public noncomputable section
namespace Clock
def ω (m x : ℝ) := √(x^2+m^2)
def action (m x : ℝ) := ω m x + m*log (x/(m+ω m x))
def phase (l m P x : ℝ) := l*log x-P*x-action m x
def latePhase (l m P x : ℝ) := l*log x-P*x-(m+m*log (x/(2*m)))
def δ (l m : ℝ) := l*log (2*l/(l+m))+m*log (2*m/(l+m))

lemma phaseDeriv (l m P x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (phase l m P) ((l-P*x-ω m x)/x) x := by
  have hw : 0 < ω m x := by unfold ω; positivity
  have he : ω m x ^ 2 = x^2+m^2 := Real.sq_sqrt (by positivity)
  have e : HasDerivAt (ω m) ((2*x)/(2*ω m x)) x := by
    unfold ω; simpa using ((((hasDerivAt_id' x).pow 2).add_const (m^2)).sqrt (by simp only [Pi.pow_apply]; positivity))
  have a := (((hasDerivAt_id' x).div (e.const_add m) (by positivity)).log (by simp only [Pi.div_apply]; positivity)).const_mul m
  have b := ((hasDerivAt_log hx.ne').const_mul l).sub ((hasDerivAt_id' x).const_mul P)
  apply (b.sub (e.add a)).congr_deriv
  simp only [Pi.div_apply]
  have hp : 0 < m + ω m x := by positivity
  field_simp
  ring_nf
  grind

/-- Evaluate the relative phase using the leading late-time action only on the hard leg. -/
lemma phaseShift (l m P y : ℝ) (hm : 0 < m) (hl : m < l) (hp : 0 < P)
    (hy : l = y + ω m y) :
    latePhase l m P ((l-m)/P) - phase l m 1 y = δ l m - (l-m)*log P := by
  have h : 0 < l := hm.trans hl
  have hd := sub_pos.mpr hl
  have hw : 0 < ω m y := by unfold ω; positivity
  have he : ω m y ^ 2 = y^2+m^2 := Real.sq_sqrt (by positivity)
  have ey : y = (l-m)*(l+m)/(2*l) := by
    apply (eq_div_iff (by positivity : 2*l ≠ 0)).mpr
    rw [hy]
    nlinarith
  have e : y/(m+ω m y) = (l-m)/(l+m) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [hy]
    nlinarith
  unfold latePhase phase δ action
  rw [e,log_div (by positivity) (by positivity : 2*m ≠ 0),
      log_div hd.ne' hp.ne', log_div hd.ne' (by positivity : l+m ≠ 0),
      log_div (by positivity : 2*l ≠ 0) (by positivity : l+m ≠ 0),
      log_div (by positivity : 2*m ≠ 0) (by positivity : l+m ≠ 0),
      show log y = log (l-m) + log (l+m) - log (2*l) by
        rw [ey,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)],
      mul_div_cancel₀ _ hp.ne']
  linarith

/-- Finite-P error of the phase, keeping the exact adiabatic action at
both saddles for the comparison. The single-soft hierarchy makes this small. -/
lemma phaseError (l m P x y : ℝ) (hm : 0 < m) (hl : m < l) (hp : 0 < P)
    (hx : 0 < x) (hard : l = P*x+ω m x) (soft : l = y+ω m y) :
    let err := δ l m - (l-m)*log P - (phase l m P x - phase l m 1 y)
    0 ≤ err ∧ err ≤ (l-m)^2/(2*m*P^2) := by
  have hd := sub_pos.mpr hl
  have hw : 0 < ω m x := by unfold ω; positivity
  have he : ω m x ^ 2 = x^2+m^2 := Real.sq_sqrt (by positivity)
  have hge : m ≤ ω m x := by nlinarith [sq_nonneg x]
  have hx' : P*x ≤ l-m := by linarith
  have e : 2*m*(ω m x-m) ≤ x^2 := by nlinarith [sq_nonneg (ω m x-m)]
  have eq : δ l m - (l-m)*log P - (phase l m P x - phase l m 1 y) =
      (l-m)*log ((l-m)/(P*x))-m*log ((m+ω m x)/(2*m)) := by
    rw [← phaseShift l m P y hm hl hp soft,sub_sub_sub_cancel_right]
    unfold latePhase phase action
    rw [mul_div_cancel₀ _ hp.ne',log_div (by positivity : (l-m)/P ≠ 0) (by positivity : 2*m ≠ 0),
      log_div hd.ne' hp.ne',log_div hx.ne' (by positivity),log_div hd.ne' (by positivity),
      log_mul hp.ne' hx.ne',log_div (by positivity) (by positivity)]
    linarith
  dsimp only
  rw [eq]
  constructor
  · have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < P*x/(l-m))) hd.le
    rw [show log (P*x/(l-m)) = -log ((l-m)/(P*x)) by rw [← log_inv,inv_div]] at a
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < (m+ω m x)/(2*m))) hm.le
    rw [mul_sub,mul_div_cancel₀ _ hd.ne'] at a
    rw [mul_sub,show m*((m+ω m x)/(2*m)) = (m+ω m x)/2 by field_simp] at b
    linarith
  · have b := mul_nonneg hm.le (log_nonneg
      (show 1 ≤ (m+ω m x)/(2*m) from (one_le_div (by positivity)).mpr (by linarith)))
    have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < (l-m)/(P*x))) hd.le
    apply (sub_le_self _ b).trans (a.trans _)
    rw [show (l-m)/(P*x)-1 = (ω m x-m)/(P*x) by field_simp; linarith]
    have g := mul_le_mul_of_nonneg_left e hp.le
    have j := mul_le_mul_of_nonneg_right hx' hx.le
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (g.trans (by nlinarith only [j] :
      P*x^2 ≤ (l-m)*x)) hd.le,g,j]
end Clock
