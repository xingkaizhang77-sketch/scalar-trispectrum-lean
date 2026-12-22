module
public import MWZ.ExchangeSqueezedPathMoving

/-! Finite-parameter prediction for the sum of the selected Wick terms
on every squeezed path. The subtraction at each hard pair is itself
the zero-soft limit of the same selected sum at that fixed pair. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Order MWZ.External MWZ.Spectrum

structure MovingResults (D : Central.Data) (p : Model) (i j s : ℝ → Vec) (u v : Vec) : Prop where
  gap : ∀ᶠ k in pos0, |mag (i k) - mag (j k)| ≤ k
  first : ∀ e x, 0<e → 0<x → Tendsto (actual p p.BG i j s e x) pos0 (𝓝 (baseline p u v e x))
  subtract : ∀ e x, 0<e → 0<x → ∀ᶠ k in pos0,
    reconstructed p p.BG i j s e x k = Selection.extracted p p.BG (i k) (j k) s e x k
  same : ∀ e x, 0<e → 0<x → Tendsto (fun k => reconstructed p p.BG i j s e x k -
    Selection.extracted p p.BG u v s e x k) pos0 (𝓝 0)
  signal : Tendsto (fun t => reconstructed p p.BG i j s t.1.1 t.1.2 t.2 -
    ↑(t.2^(3/2:ℝ)) * Central.C D p t.2) sequential (𝓝 0)
  paper : Tendsto (fun t => (actual p p.BG i j s t.1.1 t.1.2 t.2 -
    baseline p (i t.2) (j t.2) t.1.1 t.1.2 - (t.2:ℂ)^3 * (Central.EqC D p t.2:ℂ)) /
    ↑(t.2^(3/2:ℝ))) sequential (𝓝 0)

def AllPaths (D : Central.Data) (p : Model) : Prop :=
  (∃ i j s, Moving D.k i j s) ∧
  ∀ i j s, Moving D.k i j s → ∀ u v, mag u=D.k → mag v=D.k → u+v=0 →
    MovingResults D p i j s u v

theorem all_paths (D : Central.Data) (p : Model) {g : Action.Grad} {pot : Wave}
    (t : Central.Verified D p g pot) (hl : 0<p.l) : AllPaths D p := by
  constructor
  · have d := drift (Triad.ray D.k)
    rw [Triad.radial D.hk] at d
    exact ⟨_,_,_,d⟩
  intro i j s a u v hu hv hz
  obtain ⟨f,w,h,bg,_⟩ := t.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have eq : ∀ e x, 0<e → 0<x → Tendsto (fun k => reconstructed p p.BG i j s e x k -
      Selection.extracted p p.BG u v s e x k) pos0 (𝓝 0) := by
    rw [← bg]
    exact fun _ _ he hx => moving_error h hp he hx D.hk a hu hv hz
  have d : Tendsto (fun t => reconstructed p p.BG i j s t.1.1 t.1.2 t.2 -
      Selection.extracted p p.BG u v s t.1.1 t.1.2 t.2) sequential (𝓝 0) := by
    apply cascade (g := fun _ => 0) tendsto_const_nhds
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [self_mem_nhdsWithin] with x hx using eq e x he hx
  have y := d.add (t.line u v hu hv hz s a.radial).2
  simp only [sub_add_sub_cancel,add_zero] at y
  refine ⟨a.gap,?_,?_,eq,y,?_⟩
  · rw [← bg]
    exact fun _ _ he hx => moving_baseline h hp he hx D.hk a hu hv hz
  · rw [← bg]
    exact fun _ _ he hx => same_read h hp he hx D.hk a
  obtain ⟨K,route⟩ := t.triangle
  apply y.congr'
  rw [EventuallyEq,eventually_curry_iff,eventually_curry_iff]
  filter_upwards with e
  filter_upwards with x
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [reconstructed,(t.finite K route 0).2.2 k hk]
  exact convert_paper hk _ _

end MWZ.ExchangeSqueezed
