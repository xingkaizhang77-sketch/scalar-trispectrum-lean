module
public import MWZ.RimEndpoint
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Moving MWZ.Spectrum MWZ.Probe MWZ.Wedge MWZ.Join
open MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) (w : ℝ) {F : ℝ × ℝ → ℝ → ℂ}

/-- Each dilation uses the same auxiliary rate, even as that rate
tends to zero along the outer family. -/
def Small (F : ℝ × ℝ → ℝ → ℂ) :=
  ∀ v : ℝ, 0<v → Tendsto (fun x : ℝ × ℝ => F x (v*x.1)) joint (𝓝 0)
def Normal (F : ℝ × ℝ → ℝ → ℂ) :=
  Small (fun x h => F x h / (h:ℂ)^(9/2:ℂ))

lemma Small.filter (a : Small F) (s : List Labels) :
    Small (fun x h => comb p w (F x) s h) := by
  induction s with
  | nil => exact a
  | cons i s ih =>
    by_cases e : w = freqAt p i
    · simp only [comb,ite_eq_left e]; exact ih
    intro v hv
    let r := freqAt p i
    let t := stretch w r
    have u := ((ih (t*v) (mul_pos (Join.positive w r) hv)).sub
      ((ih v hv).const_mul (tone r t))).div_const (tone w t - tone r t)
    simpa only [comb,ite_eq_right e,mul_zero,sub_zero,zero_div,mul_assoc t,r,t] using u

lemma Normal.measure (a : Normal F) :
    Small (fun x h => Join.measured p w (F x) h) := by
  have g : Small (fun x h => Join.diff (F x) h) := by
    intro v hv
    have z := (a (4*v) (by positivity)).sub ((a v hv).const_mul (1/8:ℂ))
    rw [mul_zero,sub_zero] at z
    apply z.congr'
    filter_upwards [Wedge.start] with x hx
    rw [Join.normalize _ 0 (mul_pos hv hx.1),mul_assoc]
    simp only [mul_zero,sub_zero]
  intro v hv
  have e := ((Small.filter p w g Finset.univ.toList v hv).norm).div_const ‖modulated w‖
  rw [norm_zero,zero_div] at e
  apply squeeze_zero_norm' _ e
  filter_upwards [Wedge.start] with x hx
  simp only [Join.measured,norm_div,modulus w (mul_pos hv hx.1),div_one,le_refl]

def test (p : Model) (w : ℝ) (f : ℝ → ℂ) (h : ℝ) :=
  (tone w 4 * Join.measured p w f (4*h) - 8 * Join.measured p w f h) / (tone w 4 - 8)

lemma Normal.test (a : Normal F) :
    Tendsto (fun x : ℝ × ℝ => Rim.test p w (F x) x.1) joint (𝓝 0) := by
  have u := Normal.measure p w a
  simpa only [Rim.test,one_mul,mul_zero,sub_zero,zero_div] using
    (((u 4 (by norm_num)).const_mul (tone w 4)).sub
      ((u 1 one_pos).const_mul (8:ℂ))).div_const (tone w 4-8)

lemma test_sub (f g : ℝ → ℂ) (h : ℝ) :
    test p w (fun u => f u-g u) h = test p w f h - test p w g h := by
  simp only [test,Wedge.linear p w f g]
  ring

lemma clean (L B : ℂ) (f : ℝ → ℂ) {h : ℝ} (hh : 0<h) :
    test p w (fun t => f t - (t:ℂ)^3 * L - Strip.moment B t) h =
      test p w f h := by
  simp only [test,Wedge.linear p w (fun t => f t - (t:ℂ)^3*L) (Strip.moment B),
    Even.remove_cubic,mul_sub,Strip.scale_moment p w _ hh]
  ring

end MWZ.Rim
