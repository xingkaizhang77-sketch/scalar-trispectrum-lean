module
public import MWZ.MomentTags
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

open Clock.Paper
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (ha : p.α≠0)
theorem remainder (W : Cutoffs) :
    ∀ᶠ m : ℕ in atTop, smallOrder W p hk hr m := by
  obtain ⟨a,b,_,t,v,_⟩ := Tie.quad hk hr
  change gone (Tie.error W p (Geometry.quad k r 0) (Tie.quad hk hr).1 (Tie.quad hk hr).2.1)
  unfold Tie.error
  apply summed
  intro q
  apply summed
  exact fun z => tag W p a b q t v z

theorem admissible (W : Cutoffs) : ∃ m : ℕ, 0<m ∧ smallOrder W p hk hr m :=
  ((eventually_gt_atTop 0).and (remainder p hk hr W)).exists

include ht hp hk hr hs in
lemma local_limit (h : ℝ) :
    Tendsto (fun x => Join.rebuild p (entry (frame (-1) x) θ p k r s 0) h) pos0
      (𝓝 (Join.sum p (Geometry.quad k r 0) h)) := by
  obtain ⟨_,_,_,_,f,e,j,_⟩ := Tie.quad hk hr
  have a := tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    ((Tie.current_limit p hp f e j (!q) (!i)).const_mul
      (Join.packet p i (Common.arm p (Geometry.quad k r 0 1) q))).const_mul (wave p q i h)
  apply a.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have hb : -1 ≤ (frame (-1) x).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx.1⟩)]
    exact neg_le_neg hx.2.le
  obtain ⟨m,hm,r₁⟩ := admissible p hk hr (frame (-1) x)
  rw [reconstruct p _ _ (observed _ hb p hp hk hr ht hs hm r₁)]
  rfl

/-- Both parts use the same terminal time and no real switch. -/
def sample (θ : ℝ) (p : Model) (k r s h x : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * Join.rebuild p (entry (frame (-1) x) θ p k r s 0) h +
    Pure.result (frame (-1) (h*x)) θ p k (r/h) s 0 true

def total (θ : ℝ) (p : Model) (k r s h : ℝ) :=
  limUnder pos0 (sample θ p k r s h)

include ht hk hr hs hh kr ha
include hp in
theorem limit :
    Tendsto (sample θ p k r s h) pos0 (𝓝 (Tie.printed p k r s h -
     Trace.harmonics p (Span.change (Geometry.quad k r 0) h))) := by
  rw [← Tie.paper p hp hk hr hs hh kr ha,Tie.total,(Tie.total_limit p hp hk hr hs hh kr ha).limUnder_eq,
    Tie.signal,(Tie.release p hp hk hr h).limUnder_eq]
  exact ((local_limit ht p hp hk hr hs h).const_mul ((h:ℂ)^(9/2:ℂ))).add
    ((Pure.Far.late p hp ht hk kr hs ha).comp (Spectrum.shrink hh))

include hp in
theorem paper :
    total θ p k r s h = Tie.printed p k r s h -
      Trace.harmonics p (Span.change (Geometry.quad k r 0) h) :=
  (limit ht p hp hk hr hs hh kr ha).limUnder_eq

end MWZ.Moment

