module
public import MWZ.MeanWeights
/-! Measure factors in the one-vertex and two-vertex halves. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) {h : ℝ} (hh : 0 < h) (hw : w.a ≤ w.b)

def resize (hh : 0 < h) : Cutoffs :=
  restrictTo (h*w.a) (h*w.b) (mul_neg_of_pos_of_neg hh w.ha) (mul_neg_of_pos_of_neg hh w.hb)

lemma maps {n : ℕ} : MapsTo (stretch (n := n) h) (box w n) (box (resize w hh) n) :=
  fun _ ht i _ => ⟨mul_le_mul_of_nonneg_left (ht i (mem_univ _)).1 hh.le,
    mul_le_mul_of_nonneg_left (ht i (mem_univ _)).2 hh.le⟩

include hw
lemma scale (f : Wave) :
    (∫ t, f t ∂window (resize w hh)) = (h:ℂ)⁻¹^3 * ∫ t, f (h*t) ∂window w := by
  rw [window,window,Dyson.Chart.integral _ (show h*w.a ≤ h*w.b from
    mul_le_mul_of_nonneg_left hw hh.le), Dyson.Chart.integral _ hw]
  change (∫ t in h*w.a..h*w.b, (-1/(t:ℂ))^4*f t) = (h:ℂ)⁻¹^3 *
    ∫ t in w.a..w.b, (-1/(t:ℂ))^4*f (h*t)
  have e := intervalIntegral.smul_integral_comp_mul_left (a := w.a) (b := w.b)
    (fun t : ℝ => (-1/(t:ℂ))^4*f t) h
  rw [real_smul] at e
  rw [← e,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have n := ofReal_ne_zero.mpr hh.ne'
  simp only [ofReal_mul,div_eq_mul_inv,mul_inv_rev]
  field_simp

lemma one (F : Times 1 → ℂ) :
    (∫ t, F t ∂base (window (resize w hh)) 1) =
      (h:ℂ)⁻¹^3 * ∫ t, F (stretch h t) ∂base (window w) 1 := by
  have y (x : Times 1) : (![x 0] : Times 1) = x := by funext i;fin_cases i;rfl
  have z (x : Times 1) : (![h*x 0] : Times 1) = stretch h x := by funext i;fin_cases i;rfl
  have g := Split.one (resize w hh) (fun t => F ![t])
  simp only [y] at g
  rw [g,scale w hh hw,← Split.one w (fun t => F ![h*t])]
  simp only [z]

lemma two (F : Times 2 → ℂ) (hf : ContinuousOn F (box (resize w hh) 2)) :
    (∫ t, F t ∂base (window (resize w hh)) 2) =
      (h:ℂ)⁻¹^6 * ∫ t, F (stretch h t) ∂base (window w) 2 := by
  have y (x : Times 2) : (![x 0,x 1] : Times 2) = x := by funext i;fin_cases i <;> rfl
  have z (x : Times 2) : (![h*x 0,h*x 1] : Times 2) = stretch h x := by funext i;fin_cases i <;> rfl
  have u : Continuous (stretch (n := 2) h) := continuous_pi fun _ =>
    continuous_const.mul (continuous_apply _)
  have g := Split.two (resize w hh) (fun x t => F ![x,t]) (by simpa only [y])
  have j := Split.two w (fun x t => F ![h*x,h*t]) (by simp only [z];exact hf.comp u.continuousOn (maps w hh))
  simp only [y] at g
  simp only [z] at j
  rw [g,j,scale w hh hw]
  simp_rw [scale w hh hw]
  rw [integral_const_mul]
  ring
end MWZ.Mean
