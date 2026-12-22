module
public import MWZ.ShoreFar
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Linear operations on compact representatives with controlled discarded tails. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

abbrev Shape := ℝ × ℝ → ℂ
abbrev Piece := ℝ × ℝ → Times 1 → ℂ
structure Part (F : Shape) (K : Piece) : Prop where
  finite : ∀ᶠ x in Wedge.joint, Integrable (K x) (short x)
  small : Good (fun x => F x - ∫ t, K x t ∂short x)

variable {F J : Shape} {K L : Piece}
lemma Part.sub (h : Part F K) (g : Part J L) :
    Part (fun x => F x - J x) (fun x t => K x t - L x t) := by
  constructor
  · filter_upwards [h.finite,g.finite] with x m n
    exact m.sub n
  apply (h.small.sub g.small).congr
  filter_upwards [h.finite,g.finite] with x m n
  rw [integral_sub m n];ring

lemma Part.add (h : Part F K) (g : Part J L) :
    Part (fun x => F x + J x) (fun x t => K x t + L x t) := by
  constructor
  · filter_upwards [h.finite,g.finite] with x m n
    exact m.add n
  apply (h.small.add g.small).congr
  filter_upwards [h.finite,g.finite] with x m n
  rw [integral_add m n];ring

lemma Part.scale (h : Part F K) (g : ℝ → ℂ) (M : ℝ) (m : ∀ a, 0<a → ‖g a‖ ≤ M) :
    Part (fun x => g x.1 * F x) (fun x t => g x.1 * K x t) := by
  refine ⟨h.finite.mono (fun _ i => i.const_mul _), (h.small.scale g M m).congr ?_⟩
  filter_upwards with x
  rw [integral_const_mul,mul_sub]

lemma Part.mul (h : Part F K) (c : ℂ) :
    Part (fun x => c * F x) (fun x t => c * K x t) := h.scale _ ‖c‖ fun _ _ => le_rfl

lemma Part.replace (h : Part F K) (j : F =ᶠ[Wedge.joint] J)
    (e : ∀ᶠ x in Wedge.joint, K x =ᵐ[short x] L x) : Part J L := by
  constructor
  · filter_upwards [h.finite,e] with x i r
    exact i.congr r
  apply h.small.congr
  filter_upwards [j,e] with x y z
  rw [y,integral_congr_ae z]

lemma Part.shift (h : Part F K) (g : Good J) : Part (fun x => F x + J x) K := by
  refine ⟨h.finite,(h.small.add g).congr ?_⟩
  filter_upwards with x
  ring

lemma both {f : Bool → Shape} {k : Bool → Piece} (h : ∀ i, Part (f i) (k i)) :
    Part (fun x => ∑ i, f i x) (fun x t => ∑ i, k i x t) := by
  simp only [Fintype.sum_bool]
  exact (h true).add (h false)

lemma support {x : ℝ × ℝ} (hb : x.2<0) :
    ∀ᵐ t ∂short x, t 0 ∈ Icc (-1) x.2 := by
  rw [short,Wedge.window_eq (by norm_num) hb]
  filter_upwards [box_mem _] with t ht
  exact ht 0 (mem_univ 0)
end MWZ.Shore
