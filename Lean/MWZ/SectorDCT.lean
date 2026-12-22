module
public import MWZ.SectorPoints
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Simultaneous convergence of every time integral on a noncompact past domain. The same theorem covers the bent and the open paths. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable {n : ℕ} (w : Cutoffs)
abbrev Body (n : ℕ) := ∀ {u : Cutoffs}, Path u → Times n → ℂ
def Limit (θ : ℝ) (F : Body n) : Prop :=
  Integrable (F (ray w θ)) (base (Span.past w.b) n) ∧
    ∀ d : Bool, Tendsto (fun x => ∫ y, F (path (clip w x) θ d) y ∂base (window (clip w x)) n)
      atBot (𝓝 (∫ y, F (ray w θ) y ∂base (Span.past w.b) n))

theorem lift (θ : ℝ) (F : Body n)
    (hc : ∀ {u : Cutoffs} (g : Path u), ContinuousOn (F g) (box u n))
    (hp : ∀ (d : Bool) (y : Times n), Tendsto (fun x => F (path (clip w x) θ d) y) atBot
      (𝓝 (F (ray w θ) y)))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀ (u : Cutoffs), u.b = w.b → ∀ (d : Bool) (y : Times n), y ∈ box u n →
      ‖F (path u θ d) y‖ ≤ C) : Limit w θ F := by
  have := Span.total w.hb
  let μ := base (Span.past w.b) n
  let A (d : Bool) (x : ℝ) := (box (clip w x) n).indicator (F (path (clip w x) θ d))
  have m (d : Bool) (x : ℝ) : AEStronglyMeasurable (A d x) μ := by
    have h := on_box (hc (path (clip w x) θ d))
    rw [← Span.cut] at h
    exact (IntegrableOn.integrable_indicator h (Span.box_ms _)).aestronglyMeasurable
  have l (d : Bool) : ∀ᵐ y ∂μ, Tendsto (fun x => A d x y) atBot (𝓝 (F (ray w θ) y)) := by
    filter_upwards [Span.supp (n:=n) w.b w.hb] with y hy
    apply (hp d y).congr'
    filter_upwards [eventually_all.mpr (fun i : Fin n => eventually_le_atBot (y i))] with x hx
    have h : y ∈ box (clip w x) n := fun i _ =>
      ⟨(min_le_left _ _).trans (hx i),hy i (mem_univ i)⟩
    exact (indicator_of_mem h _).symm
  have bound (d : Bool) (x : ℝ) (y : Times n) : ‖A d x y‖ ≤ C := by
    unfold A
    by_cases h : y ∈ box (clip w x) n
    · rw [indicator_of_mem h]
      exact hb (clip w x) rfl d y h
    · rw [indicator_of_notMem h,norm_zero]
      exact hC
  have i : Integrable (fun _ : Times n => C) μ := integrable_const _
  constructor
  · apply i.mono' (aestronglyMeasurable_of_tendsto_ae atBot (m false) (l false))
    filter_upwards [l false] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun x => bound false x y)
  · intro d
    have t := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall (m d))
      (Eventually.of_forall fun x => Eventually.of_forall (bound d x)) i (l d)
    apply t.congr'
    filter_upwards with x
    unfold A
    rw [integral_indicator (Span.box_ms _)]
    change (∫ y, F _ y ∂(base (Span.past (clip w x).b) n).restrict (box (clip w x) n)) = _
    rw [Span.cut]
end MWZ.Sector
