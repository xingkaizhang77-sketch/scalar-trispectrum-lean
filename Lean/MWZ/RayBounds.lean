module
public import MWZ.RayVertex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A uniform estimate for the change in the full integral at fixed final surface. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

def gap (e δ f γ : ℝ) := |e-f| + |δ-γ|
lemma gap_nn (e δ f γ : ℝ) : 0 ≤ gap e δ f γ := by unfold gap; positivity
lemma gap_rates (k : Mom) (e δ f γ : ℝ) :
    |(rates k e δ).1-(rates k f γ).1| ≤ gap e δ f γ ∧
    |(rates k e δ).2-(rates k f γ).2| ≤ gap e δ f γ := by
  have a : |e-f| ≤ gap e δ f γ := le_add_of_nonneg_right (abs_nonneg _)
  have b : |e+δ-(f+γ)| ≤ gap e δ f γ := by
    rw [show e+δ-(f+γ) = (e-f)+(δ-γ) by ring]
    exact abs_add_le _ _
  unfold rates Sample.first Sample.last
  split <;> exact ⟨by assumption,by assumption⟩

def mass (w : Cutoffs) (n : ℕ) := (base (Span.past w.b) n).real univ
lemma mass_nn (w : Cutoffs) (n : ℕ) : 0≤mass w n := measureReal_nonneg

lemma compare {w : Cutoffs} {n : ℕ} {F G : Times n → ℂ} {C d : ℝ}
    (f : Integrable F (base (Span.past w.b) n)) (g : Integrable G (base (Span.past w.b) n))
    (h : ∀ t ∈ Span.region w.b n, Near (F t) (G t) (d) C) :
    ‖(∫ t, F t ∂base (Span.past w.b) n) - ∫ t, G t ∂base (Span.past w.b) n‖ ≤ mass w n * (d*C) := by
  have := Span.total w.hb
  rw [← integral_sub f g]
  have c : Integrable (fun _ : Times n => d*C) (base (Span.past w.b) n) := integrable_const _
  apply (norm_integral_le_of_norm_le c ((Span.supp w.b w.hb).mono (fun t ht => (h t ht).delta))).trans
  rw [integral_const,smul_eq_mul]
  exact le_rfl

def SameLegs (K k : Mom) := ∀ i : ℕ, i < 4 → mag (k i) = mag (K i)
def Lips (K : Mom) (σ : ℝ) (F : Mom → ℝ → ℝ → ℝ → ℂ) :=
  ∃ C, 0≤C ∧ ∀ {k : Mom} {s e δ f γ : ℝ}, SameLegs K k → 0<s → s≤σ → 0≤e → 0≤δ → 0≤f → 0≤γ →
    ‖F k s e δ - F k s f γ‖ ≤ C * gap e δ f γ
structure Balanced (K : Mom) (σ : ℝ) : Prop where
  pos : legal K
  low : 3*σ < mag (K 0)
  high : 3*σ < mag (K 2)
  left : mag (K 1) = mag (K 0)
  right : mag (K 3) = mag (K 2)

lemma Lips.sum {K : Mom} {σ : ℝ} {I : Type} [Fintype I] {F : I → Mom → ℝ → ℝ → ℝ → ℂ}
    (h : ∀ i, Lips K σ (F i)) :
    Lips K σ (fun k s e δ => ∑ i, F i k s e δ) := by
  unfold Lips at h
  choose C a b using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => a i),?_⟩
  intro k s e δ f γ m u v x y z r
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun i _ => b i m u v x y z r)

end MWZ.Pure
