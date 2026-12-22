module
public import MWZ.InclineArc
import all Clock.BDModeArcs
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! BD rays in the logarithmic coordinate. The inclination may depend on both cutoffs. No uniform lower bound on the angle is needed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

def angles := Icc (-(Real.pi/2)) 0
def segment (l m θ a b : ℝ) :=
  ∫ x : ℝ in a..b, radialLog l m (x+θ*I)
def side (l m x θ : ℝ) :=
  ∫ y : ℝ in θ..0, radialLog l m (x+y*I)

variable (l m : ℝ) (hm : m ≠ 0) {θ : ℝ}
lemma side_bound (x : ℝ) (hθ : θ ∈ angles) :
    ‖side l m x θ‖ ≤ major l m x := by
  have c : ContinuousOn (fun y : ℝ => radialLog l m (x+y*I)) angles := by
    apply (SoftRetarded.strip_cont l m).comp (by fun_prop : ContinuousOn (fun y : ℝ => (x:ℂ)+y*I) angles)
    intro y hy
    change ((x:ℂ)+y*I).im ∈ Icc _ _
    simpa using (show y ∈ Icc (-(Real.pi/2)) 0 from hy)
  exact (intervalIntegral.norm_integral_le_integral_norm hθ.2).trans
    (intervalIntegral.integral_mono_interval hθ.1 hθ.2 le_rfl
      (Eventually.of_forall fun _ => norm_nonneg _)
      (c.norm.intervalIntegrable_of_Icc (hθ.1.trans hθ.2)))

include hm in
lemma move (hθ : θ ∈ angles) (a b : ℝ) :
    segment l m θ a b = (∫ x : ℝ in a..b, radialLog l m x) -
      I*side l m b θ + I*side l m a θ := by
  have e := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (radialLog l m) ⟨a,θ⟩ ⟨b,0⟩
    ((SoftRetarded.strip_cont l m).mono (by
      intro w hw
      have r : w.im ∈ uIcc θ 0 := hw.2
      rw [uIcc_of_le hθ.2] at r
      exact ⟨hθ.1.trans r.1,r.2⟩))
    ((SoftRetarded.strip_diff l m hm).mono (by
      intro w hw
      have r : w.im ∈ Ioo θ 0 := by simpa only [min_eq_left hθ.2,max_eq_right hθ.2,mem_preimage] using hw.2
      exact ⟨hθ.1.trans_lt r.1,r.2⟩))
  simp only [ofReal_zero,zero_mul,add_zero,smul_eq_mul] at e
  unfold segment side
  linear_combination e

variable {ι : Type} {f : Filter ι} [f.IsCountablyGenerated] {a b Θ : ι → ℝ}
include hm in
theorem radial (ha : Tendsto a f atBot) (hb : Tendsto b f atTop)
    (hΘ : ∀ᶠ i in f, Θ i ∈ angles) :
    Tendsto (fun i => segment l m (Θ i) (a i) (b i)) f (𝓝 (BD.moment (BD.a l+2) m)) := by
  obtain ⟨hi,j⟩ := positive_radius l m hm
  obtain ⟨x,y⟩ := uniform_arc l m hm
  have v := intervalIntegral_tendsto_integral hi ha hb
  have A : Tendsto (fun i => side l m (a i) (Θ i)) f (𝓝 0) :=
    squeeze_zero_norm' (hΘ.mono fun i h => side_bound l m (a i) h) (x.comp ha)
  have B : Tendsto (fun i => side l m (b i) (Θ i)) f (𝓝 0) :=
    squeeze_zero_norm' (hΘ.mono fun i h => side_bound l m (b i) h) (y.comp hb)
  have e := (v.sub (B.const_mul I)).add (A.const_mul I)
  rw [j,mul_zero,sub_zero,add_zero] at e
  exact e.congr' (hΘ.mono fun i h => (move l m hm h (a i) (b i)).symm)
end MWZ.Incline
