module
public import MWZ.WedgeTotal
/-! Joint control of the time-ordered remainder up to the common future surface. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
theorem bound (ha : a<0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x in joint, ∀ t ∈ Icc (a/x.1) x.2,
      ‖Mean.normalized (W a x.2) p hi hj q ha x.1 u t‖ ≤ C*‖Trace.envelope t‖ := by
  obtain ⟨C,c,g⟩ := (normalized_bound p hj q u hi ha).exists_pos
  obtain ⟨s,hs,v,hu,r⟩ := mem_prod_iff.mp g.bound
  refine ⟨C,c,?_⟩
  filter_upwards [start,both.eventually hu] with z hz d
  rw [window_eq ha hz.2]
  have hh := hz.1
  intro t ht
  have n := ht.2.trans_lt hz.2
  have x : z.1*t ∈ Ico a 0 :=
    ⟨(div_le_iff₀' hh).mp ht.1,mul_neg_of_pos_of_neg hh n⟩
  have y := r (show (z.1*t,z.1*z.2) ∈ s ×ˢ v from ⟨(mem_principal.mp hs) x,d⟩)
  simp only [norm_one,mul_one] at y
  rw [Mean.factor _ p hi hj q u ha hh n,norm_mul]
  exact mul_le_mul_of_nonneg_right y (norm_nonneg _)

lemma point (ha : a<0) (eq : mag i = mag j) (ht : t<0) :
    Tendsto (fun x => Mean.normalized (W a x.2) p hi hj q ha x.1 u t) joint (𝓝 0) := by
  have g := ((Trace.smaller p hi hj q u eq ha).comp
    (((Mean.towards ht).comp Wedge.ht).prodMk both)).mul_const (Trace.envelope t)
  rw [zero_mul] at g
  refine g.congr' ?_
  filter_upwards [start] with x hx
  rw [window_eq ha hx.2,Mean.factor _ p hi hj q u ha hx.1 ht]
  rfl

end MWZ.Even
