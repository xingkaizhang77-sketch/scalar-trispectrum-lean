module
public import MWZ.SampleFold
/-! At fixed hard ratio use the physical, conserved six-sample channel. The soft limit is taken with the common switch going to zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
open Clock.Paper
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
variable {k r h : ℝ}
def sampled (k r δ h s : ℝ) : ℂ :=
  if hh : 0<h then channelPart (Span.phys w hh) p (s ^ ((1:ℝ)/24))
    (δ/h) (Geometry.quad k (r/h)) s false else 0

def scan (k r δ h : ℝ) : ℂ := limUnder pos0 (sampled w p k r δ h)

include H in
lemma diagonal_soft (hδ : 0≤δ) :
    Tendsto (fun s : ℝ => channelPart w p (s^((1:ℝ)/24)) δ X s false) pos0
      (𝓝 (independent w p 0 δ (X 0))) := by
  have u := extraction p H tendsto_id (Switch.positive Tilt.diagonal_rate.1)
    Tilt.diagonal_rate.2 (fun _ => w) (J := fun _ => δ) (.of_forall fun _ => hδ) false
  have t := (independent_off w p δ H.lower H.refband (by rw [H.zero.1,H.zero.2,add_zero])).comp
    Tilt.diagonal_rate.1
  simpa only [id_eq,Function.comp_apply,Bool.false_eq_true,ite_false,sub_add_cancel,zero_add]
    using u.add t

theorem physical (hd : 0≤δ) (hk : 0<k) (hr : 0<r) (hh : 0<h) (lt : k<r/h) :
    Tendsto (sampled w p k r δ h) pos0 (𝓝 (Join.integral w p (Geometry.quad k r 0) δ h)) := by
  obtain ⟨Y,F,m⟩ := Common.physical hk hr hh lt.le
  have d := div_pos hr hh
  rw [Common.sorted_quad hk d lt.le] at m
  have ord : mag (Span.change (Geometry.quad k r 0) h 0)+mag (Span.change (Geometry.quad k r 0) h 1) <
      mag (Span.change (Geometry.quad k r 0) h 2)+mag (Span.change (Geometry.quad k r 0) h 3) := by
    rw [← m]
    obtain ⟨a,b,c,g⟩ := Geometry.lengths hk d (left_mem_Icc.mpr (lt_min hk d).le)
    simpa [Geometry.quad,Link.mom,a,b,c,g] using add_lt_add lt lt
  rw [← anchor w p δ _ hh ord,← m]
  unfold sampled
  simp only [dite_eq_left hh]
  exact diagonal_soft _ p _ F (div_nonneg hd hh.le)

lemma exact_scan (hd : 0≤δ) (hk : 0<k) (hr : 0<r) :
    scan w p k r δ =ᶠ[pos0] Join.integral w p (Geometry.quad k r 0) δ := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk)] with x hx
  have u : k<r/x := by rw [lt_div_iff₀ hx.1,mul_comm]; exact (lt_div_iff₀ hk).mp hx.2
  exact (physical w p δ hd hk hr hx.1 u).limUnder_eq

end MWZ.Sample
