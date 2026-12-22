module
public import MWZ.LogPlaneRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Waveform from contour integrals. Only the finite endpoints are prescribed. No claim that an open past endpoint may be substituted for a real one. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Spectrum MWZ.Window MWZ.Probe MWZ.Moving Clock.Paper
variable (p : Model) (H : Family) (k r h s : ℝ)

def sample (δ : ℝ) (w : Cutoffs) (x t : ℝ) : ℂ :=
  if hx : 0<x then portion p (t ^ ((1:ℝ)/24)) (δ/x) H k (r/x) (Span.phys w hx) t false else 0

def scan (δ : ℝ) (w : Cutoffs) (x : ℝ) := limUnder pos0 (sample p H k r δ w x)

def result := Inner.scans p (scan p H k r) h

def nonlocalAt (z : ℕ × ℝ × ℝ) :=
  let t := Probe.path p.m s z.1
  portion p (t^((1:ℝ)/24)) 0 H k (r/h) (Switch.windowAt z.2) t true

def signal :=
  limUnder pos0 (fun e => limUnder pos0 (result p H k r h e)) +
    limUnder ((atTop : Filter ℕ).curry Tilt.ends) (nonlocalAt p H k r h s)

lemma scan_real (δ : ℝ) (w : Cutoffs) (x : ℝ) :
    scan p H k r δ w x = Sample.scan w p k r δ x := by
  unfold scan Sample.scan limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_cases a : 0<x
  · simp only [sample,Sample.sampled,dite_eq_left a]
    exact portion_eq _ _ _ _ _ _ ht false
  · simp only [sample,Sample.sampled,dite_eq_right a]

lemma result_real : result p H k r h = Inner.result p k r h := by
  have eq : scan p H k r = (fun d w => Sample.scan w p k r d) :=
    funext fun d => funext fun w => funext fun x => scan_real p H k r d w x
  rw [result,eq,Inner.result]

lemma waveform (hs : 0<s) : signal p H k r h s = Inner.signal p k r h s := by
  have eq : nonlocalAt p H k r h s = Replay.sampleAt p (Geometry.quad k (r/h)) s := by
    funext z
    have u : 0 < Probe.path p.m s z.1 := by unfold Probe.path Probe.gain; positivity
    exact portion_eq _ _ _ H _ _ u true
  rw [signal,eq,result_real]
  rfl

theorem paper (hk : 0<k) (hr : 0<r) (kr : k≤r) (hp : 0<p.l) (ha : p.α≠0)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hh : 0<h) (le : k≤r/h) (hs : 0<s) :
    signal p H k r h s =
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ) -
        Trace.harmonics p (Span.change (Geometry.quad k r 0) h) := by
  rw [waveform p H k r h s hs]
  exact (Inner.paper p hk hr kr hp ha g pot hg h hh le).2 s hs
end MWZ.LogPlane
