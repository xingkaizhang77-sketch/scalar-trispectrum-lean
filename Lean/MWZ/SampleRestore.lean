module
public import MWZ.SamplePhysical
/-! Reconstruct each signed tone directly from the limit of full Hankel samples. No continuity assumption on the readout is necessary. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Spectrum MWZ.Join
variable {F G : ℝ → ℂ}
lemma filter_congr (r : ℝ) (h : F =ᶠ[pos0] G) (L : List Labels) :
    comb p r F L =ᶠ[pos0] comb p r G L := by
  induction L with
  | nil => exact h
  | cons i S ih =>
    by_cases g : r = freqAt p i
    · simp only [comb,ite_eq_left g];exact ih
    · filter_upwards [ih,(shrink (Join.positive r (freqAt p i))).eventually ih] with t a b
      simp only [comb,ite_eq_right g,a,b]

lemma rebuild_congr (h : F =ᶠ[pos0] G) (x : ℝ) :
    rebuild p F x = rebuild p G x := by
  have d : diff F =ᶠ[pos0] diff G := by
    filter_upwards [h,(shrink (by norm_num : (0:ℝ)<4)).eventually h] with t a b
    simp only [diff,a,b]
  apply Finset.sum_congr rfl
  intro r _
  have h' : measured p r F =ᶠ[pos0] measured p r G := by
    filter_upwards [filter_congr p r d Finset.univ.toList] with y u
    simp only [measured,u]
  unfold Filter.limUnder;rw [Filter.map_congr h']

open Clock.InIn
def result (k r x : ℝ) :=
  Join.avg (fun d W => (x:ℂ)^(9/2:ℂ) * Join.rebuild p (scan W p k r d) x)

lemma compare {k r : ℝ} (hk : 0<k) (hr : 0<r) (x : ℝ) {z : ℂ} :
    Evaluates (result p k r x) z ↔
      Evaluates (Join.read p (Geometry.quad k r 0) x) z := by
  have eq (e : ℝ) (he : 0<e) : result p k r x e =
      Join.read p (Geometry.quad k r 0) x e := by
    unfold result Join.read Join.avg
    simp only [rebuild_congr p (exact_scan _ p (min e 1) (lt_min he one_pos).le hk hr)]
  constructor
  · rintro ⟨L,A,B⟩
    exact ⟨L,fun e he => by rw [← eq e he];exact A e he,B⟩
  · rintro ⟨L,A,B⟩
    exact ⟨L,fun e he => by rw [eq e he];exact A e he,B⟩

end MWZ.Sample
