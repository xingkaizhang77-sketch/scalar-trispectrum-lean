module
public import MWZ.RimGain
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {L x y s m U V H z t : ℝ} {f g : EndPt} (l : 0<L)
    (h : Hard L m H) (hh : 0≤H) (hs : 0<s)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0)

def coupled (m s x y : ℝ) (f g : EndPt) :=
  ∑ a, ∑ b, f a*g b*rline (mode s m) x y a b

include l h hh hs hx hy
lemma join (j : Endpoint (r L x) U f) (w : Endpoint (r L y) V g) (_v : 0≤z)
    (e : U*V ≤ z*max (r L x^7) (r L y^7)) :
    ‖coupled m s x y f g‖ ≤ 2*z*H*r L x^13*r L y^13 := by
  have u := j.pos
  have p := w.pos
  have px := (rp l hx.2).le
  have py := (rp l hy.2).le
  unfold coupled
  rcases le_or_gt x y with a|a
  · rw [max_eq_left (pow_le_pow_left₀ py (rm l a hy.2) 7)] at e
    simp_rw [laterR _ a,← Finset.sum_mul,← Finset.mul_sum]
    have k (i : Bool) : ‖f i * (∑ b, g b) * rline (mode s m) x y i true‖ ≤
        z*H*r L x^13*r L y^13 := by
      rw [norm_mul,norm_mul]
      apply (mul_le_mul (mul_le_mul (j.bound _) w.cancel (norm_nonneg _) u)
        (h _ hs _ hx _ hy _ _) (norm_nonneg _) (by positivity)).trans
      rw [← mul_assoc U V]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity : 0≤r L y^7))
        (by positivity : 0≤H*r L x^6*r L y^6)).trans (le_of_eq (by ring))
    exact (boolnorm k).trans (le_of_eq (by ring))
  · rw [max_eq_right (pow_le_pow_left₀ px (rm l a.le hx.2) 7)] at e
    rw [Finset.sum_comm]
    simp_rw [laterL _ a,← Finset.sum_mul]
    have k (i : Bool) : ‖(∑ b, f b) * g i * rline (mode s m) x y true i‖ ≤
        z*H*r L x^13*r L y^13 := by
      rw [norm_mul,norm_mul]
      apply (mul_le_mul (mul_le_mul j.cancel (w.bound _) (norm_nonneg _) (by positivity))
        (h _ hs _ hx _ hy _ _) (norm_nonneg _) (by positivity)).trans
      rw [mul_right_comm U _ V]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity : 0≤r L x^7))
        (by positivity : 0≤H*r L x^6*r L y^6)).trans (le_of_eq (by ring))
    exact (boolnorm k).trans (le_of_eq (by ring))

lemma weighted (j : Endpoint (r L x) U f) (w : Endpoint (r L y) V g)
    (ht : t<0) (b : Boost L x t U f ∨ Boost L y t V g) :
    ‖t‖^2*‖coupled m s x y f g‖ ≤ L^2*(2*(U*V)*H*r L x^13*r L y^13) := by
  have p := j.pos
  have q := w.pos
  have a := (rp l ht).le
  rw [Real.norm_eq_abs,abs_of_neg ht,r4 l ht,mul_pow,← pow_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show 4*2=(8:ℕ) by decide,← Real.norm_of_nonneg a]
  rw [← norm_real,← norm_pow,← norm_mul]
  rcases b with b|b
  · have u := join l h hh hs hx hy b w (mul_nonneg p q)
      (by rw [mul_right_comm U];exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    simpa only [coupled,liftEnd,Finset.mul_sum,mul_assoc] using u
  · have u := join l h hh hs hx hy j b (mul_nonneg p q)
      (by rw [← mul_assoc U V];exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    simpa only [coupled,liftEnd,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using u

end MWZ.Rim
