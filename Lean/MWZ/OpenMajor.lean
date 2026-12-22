module
public import MWZ.OpenPath
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A weighted majorant controls both passage to the limit and integration against the other end. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable {ι α : Type} {l : Filter ι} [MeasurableSpace α] {μ : Measure α}
    {F : ι → ℝ → α → ℂ} {V : ℝ → α → ℂ} {o : Bool}

def UniformMajor (μ : Measure α) (l : Filter ι) (o : Bool) (F : ι → ℝ → α → ℂ) :=
  ∀ d : ℝ, 0<d → ∃ m : α → ℝ, Integrable m μ ∧ ∀ᶠ x in l, ∀ c,
    ∀ᵐ y ∂μ, Rate.weight d c o * ‖F x c y‖ ≤ m y

lemma weighted_int (h : UniformMajor μ l o F)
    (m : ∀ᶠ x in l, ∀ c, AEStronglyMeasurable (F x c) μ) :
    ∀ᶠ x in l, ∀ c, Integrable (F x c) μ := by
  obtain ⟨a,j,b⟩ := h _ one_pos
  filter_upwards [m,b] with x k g
  intro c
  apply (j.div_const (Rate.weight 1 c o)).mono' (k c)
  filter_upwards [g c] with y hy
  exact (le_div_iff₀' (Rate.weights one_pos c o).1).mpr hy

lemma integrate [l.IsCountablyGenerated] (h : UniformMajor μ l o F)
    (m : ∀ᶠ x in l, ∀ c, AEStronglyMeasurable (F x c) μ)
    (t : ∀ c, ∀ᵐ y ∂μ, Tendsto (fun x => F x c y) l (𝓝 (V c y))) :
    Tame l o (fun x c => ∫ y, F x c y ∂μ) (fun c => ∫ y, V c y ∂μ) := by
  constructor
  · intro c
    obtain ⟨a,j,b⟩ := h _ one_pos
    refine tendsto_integral_filter_of_dominated_convergence _ (m.mono fun _ i => i c)
      ?_ (j.div_const (Rate.weight 1 c o)) (t c)
    filter_upwards [b] with x g
    filter_upwards [g c] with y hy
    exact (le_div_iff₀' (Rate.weights one_pos c o).1).mpr hy
  intro d hd
  obtain ⟨a,j,b⟩ := h _ hd
  refine ⟨∫ y, a y ∂μ,?_⟩
  filter_upwards [b] with x g
  intro c
  rw [← Real.norm_of_nonneg (Rate.weights hd c o).1.le,← norm_smul,← integral_smul]
  apply norm_integral_le_of_norm_le j
  filter_upwards [g c] with y hy
  rw [norm_smul,Real.norm_of_nonneg (Rate.weights hd c o).1.le]
  exact hy
end MWZ.OpenEnd
