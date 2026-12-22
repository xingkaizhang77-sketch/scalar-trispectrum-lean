module
public import MWZ.CrossPath
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.Pure MWZ.LogPlane MWZ.Spectrum MWZ.Probe MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Late
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (ha : p.α≠0)

/-- The observable contains neither an extrapolation parameter nor the subtracted background. -/
def lateRead (θ : ℝ) (p : Model) (k r s h : ℝ) :=
  ∑ w ∈ Finset.univ.image (Spectrum.freqAt p), Spectrum.tone w h * limUnder pos0 (fun u =>
    limUnder future (fun b => Shore.inspect p w (Rim.direct θ p k r s 0) (u,b)))

/-- Take the common endpoint first on the local and nonlocal contributions. -/
def waveform (θ : ℝ) (p : Model) (k r s h : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * lateRead θ p k r s h +
    limUnder pos0 (fun x => Pure.result (frame (-1) (h*x)) θ p k (r/h) s 0 true)

include ht hp hk hr hs in
theorem rebuild (x : ℝ) :
    lateRead θ p k r s x = Join.sum p (Geometry.quad k r 0) x := by
  have j (w : ℝ) := (tones ht p hp hk hr hs w).2.2.limUnder_eq
  simp only [lateRead,j,Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have g (i : Join.Labels) : Spectrum.freqAt p i ∈ Finset.univ.image (Spectrum.freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,g,ite_true,Fintype.sum_prod_type]
  rfl

include ht hp hk hr hs in
theorem local_agreement (x : ℝ) :
    Tendsto (fun b => Join.rebuild p (Moment.entry (frame (-1) b) θ p k r s 0) x)
      pos0 (𝓝 (lateRead θ p k r s x)) := by
  rw [rebuild ht p hp hk hr hs]
  exact Moment.local_limit ht p hp hk hr hs x

include ht hk hr hs hh kr ha

include hp in
theorem agreement :
    Tendsto (Moment.sample θ p k r s h) pos0 (𝓝 (waveform θ p k r s h)) := by
  have d := (Pure.Far.late p hp ht hk kr hs ha).comp (Spectrum.shrink hh)
  have y := ((local_agreement ht p hp hk hr hs h).const_mul ((h:ℂ)^(9/2:ℂ))).add d
  unfold waveform
  rw [show limUnder pos0 (fun x => Pure.result (frame (-1) (h*x)) θ p k (r/h) s 0 true) =
    _ from d.limUnder_eq]
  exact y

include hp in
theorem same : waveform θ p k r s h = Moment.total θ p k r s h :=
  (agreement ht p hp hk hr hs hh kr ha).limUnder_eq.symm

include hp in
theorem paper :
    waveform θ p k r s h = Tie.printed p k r s h -
      Trace.harmonics p (Span.change (Geometry.quad k r 0) h) :=
  tendsto_nhds_unique (agreement ht p hp hk hr hs hh kr ha) (Moment.limit ht p hp hk hr hs hh kr ha)

end MWZ.Cross
