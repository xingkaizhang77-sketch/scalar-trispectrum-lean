module
public import MWZ.SampleRestore
/-! Add the two nonlocal components in their own order of limits. The reference local term in this comparison is not used to define the samples. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
open Clock.Paper Clock.InIn
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)

theorem baseline (X : ℝ → Mom) (s : ℝ) (b : Bool) :
    channelPart w p e 0 X s b = Switch.channelPart w p e X s b := by
  simp only [channelPart,Switch.channelPart,read,Switch.read,same]

def oscillations (X : ℝ → Mom) (A : ℂ) (z : ℝ × ℝ × ℝ) :=
  A + channelPart (Switch.windowAt z.2) p (z.1^((1:ℝ)/24)) 0 X z.1 true

include H in
theorem add_local (ha : p.α≠0) (A B : ℂ) :
    Tendsto (fun z : ℝ × ℝ × ℝ => oscillations p X A z - (B + printed p z.1 (X 0)))
      (pos0.curry Tilt.ends) (𝓝 (A-B)) := by
  have u := (Switch.nonlocal_check p H tendsto_id Tilt.diagonal_rate.1 Tilt.diagonal_rate.2 ha).const_add (A-B)
  rw [add_zero] at u
  apply u.congr'
  apply Eventually.of_forall
  intro z
  simp only [oscillations,baseline,id_eq]
  abel

variable {k r h : ℝ}
theorem wave (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α≠0) (hk : 0<k) (hr : 0<r) (kr : k≤r)
    (hh : 0<h) (le : k≤r/h) :
    Evaluates (result p k r h) (Local.printedLocal p k (r/h) -
      (h:ℂ)^(9/2:ℂ) * released p (Geometry.quad k r 0) h) :=
  (compare p hk hr h).mpr (((Join.paper p g pot hg hl ha hk hr kr).1 h hh le).2.1)

end MWZ.Sample
