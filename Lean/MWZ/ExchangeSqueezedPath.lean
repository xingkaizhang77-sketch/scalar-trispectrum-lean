module
public import MWZ.ExchangeSqueezedPathLimit

/-! Follow the physical three-leg path all the way from the selected
Wick sum to the attached finite signal. Read k first, then x, then e. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum

structure Results (D : Central.Data) (p : Model) (i j s : ℝ → Vec) (r : Vec) : Prop where
  exactWick : ∀ e x k, 0<e → 0<x → 0<k → Triangle D.k k (i k) (j k) (s k) →
    actual p p.BG i j s e x k = Selection.cube p p.BG (-r) r s e x k -
      correction D.k k * column p p.BG r (s k) e x
  second : ∀ e x, 0<e → 0<x → Tendsto (fun k => (actual p p.BG i j s e x k -
    Selection.cube p p.BG (-r) r s e x k)/(k:ℂ)^2) pos0
    (𝓝 (-pedestalColumn p r e x / (2*(D.k:ℂ)^2)))
  first : ∀ e x, 0<e → 0<x → Tendsto (actual p p.BG i j s e x) pos0
    (𝓝 (baseline p (-r) r e x))
  same : Tendsto (fun t => read p p.BG i j s t.1.1 t.1.2 t.2 -
    Selection.extracted p p.BG (-r) r s t.1.1 t.1.2 t.2) sequential (𝓝 0)
  signal : Tendsto (fun t => read p p.BG i j s t.1.1 t.1.2 t.2 -
    ↑(t.2^(3/2:ℝ)) * Central.C D p t.2) sequential (𝓝 0)
  paper : Tendsto (fun t => (actual p p.BG i j s t.1.1 t.1.2 t.2 -
    baseline p (-r) r t.1.1 t.1.2 - (t.2:ℂ)^3 * (Central.EqC D p t.2:ℂ)) /
    ↑(t.2^(3/2:ℝ))) sequential (𝓝 0)

def Verified (D : Central.Data) (p : Model) : Prop :=
  (∃ i j s, Family D.k i j s) ∧
  ∀ i j s, Family D.k i j s → ∀ r, mag r = D.k → Results D p i j s r

lemma convert_paper {k : ℝ} (hk : 0<k) (z w : ℂ) :
    z / (↑(k^(3/2:ℝ)):ℂ) - ↑(k^(3/2:ℝ)) * w =
    (z - (k:ℂ)^3 * w) / ↑(k^(3/2:ℝ)) := by
  have m := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk (3/2:ℝ)).ne'
  have d : k^(3:ℕ) = k^(3/2:ℝ) * k^(3/2:ℝ) := by
    rw [← Real.rpow_add hk,show (3/2:ℝ)+3/2=↑(3:ℕ) by norm_num,Real.rpow_natCast]
  have d' := congrArg ofReal d
  push_cast at d'
  rw [d']
  field_simp

theorem verify (D : Central.Data) (p : Model) {g : Action.Grad} {pot : Wave}
    (t : Central.Verified D p g pot) (hl : 0<p.l) : Verified D p := by
  refine ⟨realized D.hk,?_⟩
  intro i j s a r hr
  obtain ⟨f,v,h,bg,_⟩ := t.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have lim : ∀ e x, 0<e → 0<x → Tendsto (actual p p.BG i j s e x) pos0
      (𝓝 (baseline p (-r) r e x)) := by
    rw [← bg]
    exact fun _ _ he hx => physical_limit h hp D.hk hr a he hx
  have d : Tendsto (fun t => read p p.BG i j s t.1.1 t.1.2 t.2 -
      Selection.extracted p p.BG (-r) r s t.1.1 t.1.2 t.2) sequential (𝓝 0) := by
    rw [← bg]
    apply cascade (g := fun _ => 0) tendsto_const_nhds
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [self_mem_nhdsWithin] with x hx using residual h hp D.hk hr a he hx
  have old := (t.line (-r) r ((mag_flip r).trans hr) hr (neg_add_cancel r) s a.radial).2
  have y := d.add old
  simp only [sub_add_sub_cancel,add_zero] at y
  refine ⟨?_,?_,lim,d,y,?_⟩
  · rw [← bg]
    exact fun _ _ _ he hx hk T => agree h hp D.hk hr he hx hk T
  · rw [← bg]
    exact fun _ _ he hx => quadratic h hp D.hk hr a he hx
  obtain ⟨K,route⟩ := t.triangle
  apply y.congr'
  rw [EventuallyEq,eventually_curry_iff,eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with e he
  filter_upwards [self_mem_nhdsWithin] with x hx
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [read,(lim e x he hx).limUnder_eq,(t.finite K route 0).2.2 k hk]
  exact convert_paper hk _ _

end MWZ.ExchangeSqueezed
