module
public import MWZ.RayPoints
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Joint cutoff limit on a contour with real final endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {n : ℕ} (w : Cutoffs)
def Limit (θ φ : ℝ) (F : Body n) : Prop :=
  Integrable (F (ray w θ)) (base (Span.past w.b) n) ∧
    Tendsto (fun x => ∫ y, F (curve (clip w x) θ φ) y ∂base (window (clip w x)) n)
      atBot (𝓝 (∫ y, F (ray w θ) y ∂base (Span.past w.b) n))

theorem lift (θ φ : ℝ) (F : Body n)
    (hc : ∀ {u : Cutoffs} (g : Path u), ContinuousOn (F g) (box u n))
    (hp : ∀ (y : Times n), Tendsto (fun x => F (curve (clip w x) θ φ) y) atBot
      (𝓝 (F (ray w θ) y)))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀ (u : Cutoffs), u.b = w.b → ∀ (y : Times n), y ∈ box u n →
      ‖F (curve u θ φ) y‖ ≤ C) : Limit w θ φ F := by
  have := Span.total w.hb
  let μ := base (Span.past w.b) n
  let A (x : ℝ) := (box (clip w x) n).indicator (F (curve (clip w x) θ φ))
  have m (x : ℝ) : AEStronglyMeasurable (A x) μ := by
    have h := on_box (hc (curve (clip w x) θ φ))
    rw [← Span.cut] at h
    exact (IntegrableOn.integrable_indicator h (Span.box_ms _)).aestronglyMeasurable
  have l : ∀ᵐ y ∂μ, Tendsto (fun x => A x y) atBot (𝓝 (F (ray w θ) y)) := by
    filter_upwards [Span.supp (n:=n) w.b w.hb] with y hy
    apply (hp y).congr'
    filter_upwards [eventually_all.mpr (fun i : Fin n => eventually_le_atBot (y i))] with x hx
    have h : y ∈ box (clip w x) n := fun i _ =>
      ⟨(min_le_left _ _).trans (hx i),hy i (mem_univ i)⟩
    exact (indicator_of_mem h _).symm
  have bound (x : ℝ) (y : Times n) : ‖A x y‖ ≤ C := by
    unfold A
    by_cases h : y ∈ box (clip w x) n
    · rw [indicator_of_mem h]
      exact hb (clip w x) rfl y h
    · rw [indicator_of_notMem h,norm_zero]
      exact hC
  have i : Integrable (fun _ : Times n => C) μ := integrable_const _
  constructor
  · apply i.mono' (aestronglyMeasurable_of_tendsto_ae atBot m l)
    filter_upwards [l] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun x => bound x y)
  · have t := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m)
      (Eventually.of_forall fun x => Eventually.of_forall (bound x)) i l
    apply t.congr'
    filter_upwards with x
    unfold A
    rw [integral_indicator (Span.box_ms _)]
    change (∫ y, F _ y ∂(base (Span.past (clip w x).b) n).restrict (box (clip w x) n)) = _
    rw [Span.cut]
end MWZ.Pure
