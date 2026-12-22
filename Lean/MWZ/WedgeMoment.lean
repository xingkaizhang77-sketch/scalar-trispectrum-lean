module
public import MWZ.WedgePaths
/-! The same seven later moments for joint limits and for the common final time taken first. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {a : ℝ} (ha : a<0) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (he : 0<e) (he' : e≤1)

include ha hk hl he he' in
lemma moment :
    Tendsto (fun x : ℝ × ℝ => Switch.fold (back (W a x.2) x.1) p e k l q u)
      joint (𝓝 (Switch.arm p k l q u e)) := by
  have t := ((early ha).comp ht).prodMk bt
  apply ((Switch.arm_window p hk hl q u he he').comp t).congr'
  filter_upwards [start] with x hx
  simp only [Function.comp_apply,returned ha hx.2 hx.1]

lemma iterated {F : ℝ × ℝ → ℂ} {G : ℝ → ℂ} {z : ℂ}
    (f : Tendsto F joint (𝓝 z))
    (g : ∀ᶠ t in pos0, Tendsto (fun b => F (t,b)) future (𝓝 (G t))) :
    Tendsto G pos0 (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs,t,ht',h⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp f _ (half_pos hε))
  filter_upwards [hs,g] with a ha ga
  have m : ∀ᶠ b in future, dist (F (a,b)) z ≤ ε/2 := by
    filter_upwards [ht'] with b hb
    exact le_of_lt (show dist (F (a,b)) z < ε/2 from h (show (a,b) ∈ s ×ˢ t from ⟨ha,hb⟩))
  exact (le_of_tendsto (ga.dist tendsto_const_nhds) m).trans_lt (half_lt_self hε)

include ha hk hl he he' in
lemma cut_limit :
    Tendsto (fun h => cutArm p (a/h) k l q u e) pos0 (𝓝 (Switch.arm p k l q u e)) := by
  apply iterated (moment p q u ha hk hl he he')
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply (finish p hk hl (q:=q) (u:=u) (div_neg_of_neg_of_pos ha (mem_Ioi.mp hh)) he he').congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [returned ha (mem_Iio.mp hb) (mem_Ioi.mp hh)]

end MWZ.Wedge
