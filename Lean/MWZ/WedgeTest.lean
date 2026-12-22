module
public import MWZ.WedgeRoot
/-! Stability of the measured harmonics with independently moving upper endpoints. Each group of frequency samples uses its own common window parameter. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Join
variable (r : ℝ) (F G : ℝ → ℝ → ℂ)

lemma dilation {v : ℝ} (hv : 0<v) :
    Tendsto (fun t : ℝ × ℝ => (v*t.1,t.2)) joint joint :=
  ((Spectrum.shrink hv).comp ht).prodMk bt

lemma compare_comb (g : Tendsto (fun t : ℝ × ℝ => F t.2 t.1 - G t.2 t.1) joint (𝓝 0))
    (s : List Labels) :
    Tendsto (fun t : ℝ × ℝ => comb p r (F t.2) s t.1 - comb p r (G t.2) s t.1)
      joint (𝓝 0) := by
  induction s with
  | nil => exact g
  | cons i s ih =>
    by_cases h : r = freqAt p i
    · simp only [comb,ite_eq_left h];exact ih
    let z := freqAt p i
    let c := stretch r z
    have l := ((ih.comp (dilation (Join.positive r z))).sub
      (ih.const_mul (tone z c))).div_const (tone r c - tone z c)
    rw [mul_zero,sub_zero,zero_div] at l
    apply l.congr
    intro t
    simp only [Function.comp_apply,comb,ite_eq_right h,c,z]
    ring

lemma compare_diff (g : Tendsto (fun t : ℝ × ℝ => (F t.2 t.1 - G t.2 t.1) /
    (t.1:ℂ)^(9/2:ℂ)) joint (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => diff (F t.2) t.1 - diff (G t.2) t.1) joint (𝓝 0) := by
  have v := (g.comp (dilation (by norm_num : (0:ℝ)<4))).sub (g.const_mul (1/8:ℂ))
  rw [mul_zero,sub_zero] at v
  apply v.congr'
  filter_upwards [start] with t ht'
  rw [normalize _ 0 ht'.1,normalize _ 0 ht'.1]
  simp only [Function.comp_apply,mul_zero,sub_zero,sub_div]
  ring

lemma compare_read (g : Tendsto (fun t : ℝ × ℝ => (F t.2 t.1 - G t.2 t.1) /
    (t.1:ℂ)^(9/2:ℂ)) joint (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => Join.measured p r (F t.2) t.1 -
      Join.measured p r (G t.2) t.1) joint (𝓝 0) := by
  have v := ((compare_comb p r (fun b => diff (F b)) (fun b => diff (G b))
    (compare_diff F G g) Finset.univ.toList).norm).div_const ‖modulated r‖
  rw [norm_zero,zero_div] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [start] with t ht'
  simp only [Join.measured,← sub_div,norm_div,modulus r ht'.1,div_one,le_refl]

lemma linear (F G : ℝ → ℂ) :
    Join.measured p r (fun h => F h - G h) h =
      Join.measured p r F h - Join.measured p r G h := by
  have k (s : List Labels) (t : ℝ) :
      comb p r (diff (fun x => F x - G x)) s t =
        comb p r (diff F) s t - comb p r (diff G) s t := by
    induction s generalizing t with
    | nil => simp only [comb,Join.diff];ring
    | cons i s ih =>
      by_cases u : r = freqAt p i
      · simp only [comb,ite_eq_left u,ih]
      · simp only [comb,ite_eq_right u,ih];ring
  simp only [Join.measured,k,sub_div]

end MWZ.Wedge
