module
public import MWZ.OpenMajor
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The unbounded early time on either wedge is integrated before taking any norm. The later time is restricted by the final surface or by a current on the other end. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable {ι : Type} {l : Filter ι} {E B : ι → ℝ} {b β : ℝ} {f g : Wave} (A : Early β f)
    (L : Later β g) (H : Path l E B b) (o : Bool)

def line (f g : Wave) (o : Bool) (e b c : ℝ) : Wave :=
  (strip b c o).indicator (fun z => Early.tailValue f e z * g z)

def endpoint (g : Wave) (o : Bool) (b c : ℝ) :=
  ∫ z in Ioi (0:ℝ), (strip b c o).indicator (fun t => A.tailLimit t * g t) z

include A in
lemma tail_meas (e : ℝ) : StronglyMeasurable (Early.tailValue f e) := by
  let s := {x : ℝ × ℝ | max x.1 1 < x.2}
  have h : MeasurableSet s := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : ContinuousOn (fun x : ℝ × ℝ => Past.part e 0 x.2 0 * f x.2) s := by
    apply ContinuousOn.mul (by unfold Past.part;fun_prop)
    exact fun x hx => ((A.deriv x.2 ((le_max_right _ _).trans (le_of_lt hx))).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  have m := (b.measurable_piecewise (g := fun _ => 0) continuousOn_const h).stronglyMeasurable
  convert m.integral_prod_right' (ν := volume) using 1
  funext z
  rw [Early.tailValue,← integral_indicator measurableSet_Ioi]
  congr 1


include A L in
lemma line_meas (e b c : ℝ) : AEStronglyMeasurable (line f g o e b c)
    (volume.restrict (Ioi (0:ℝ))) :=
  ((tail_meas A e).aestronglyMeasurable.mul
    (L.cont.aestronglyMeasurable measurableSet_Ioi)).indicator (strip_ms b c o)

include A L H in
lemma line_major : UniformMajor (volume.restrict (Ioi (0:ℝ))) l o
    (fun x => line f g o (E x) (B x)) := by
  intro d hd
  refine ⟨_,L.major.const_mul (A.maxCost * (1+1/d)),?_⟩
  filter_upwards [H.lower,H.shrinks.eventually self_mem_nhdsWithin] with x hx he
  intro c
  have n : 0 ≤ A.maxCost := by
    have a := A.c
    have m := sub_pos.mpr A.order
    unfold Early.maxCost Early.cost Early.M Early.N
    positivity
  filter_upwards with z
  have h := zero_lt_one.trans_le (le_max_right z (1:ℝ))
  by_cases j : z ∈ strip (B x) c o
  · rw [line,indicator_of_mem j,norm_mul,← mul_assoc]
    rw [← mul_assoc (A.maxCost * (1+1/d))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (A.pbound (mem_Ioi.mp he) z) (Rate.weights hd c o).1.le).trans
    rw [← mul_assoc, mul_left_comm (Rate.weight d c o) A.maxCost]
    gcongr
    exact (mul_le_mul_of_nonneg_left (strip_le hx j) (Rate.weights hd c o).1.le).trans (paid hd c o)
  rw [line,indicator_of_notMem j,norm_zero,mul_zero]
  positivity

include A L H in
lemma line_int : ∀ᶠ x in l, ∀ c, IntegrableOn (line f g o (E x) (B x) c) (Ioi 0) :=
  weighted_int (line_major A L H o) (.of_forall fun _ c => line_meas A L o _ _ c)

include L H in
theorem line_limit [l.IsCountablyGenerated] :
    Tame l o (fun x c => ∫ z in Ioi (0:ℝ), line f g o (E x) (B x) c z) (endpoint A g o b) := by
  refine integrate (line_major A L H o) (.of_forall fun _ c => line_meas A L o _ _ c)
    (V:=fun c => (strip b c o).indicator (fun t => A.tailLimit t * g t)) ?_
  intro c
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  by_cases j : z ∈ strip b c o
  · rw [indicator_of_mem j]
    apply (((A.converges z).comp H.shrinks).mul_const (g z)).congr'
    filter_upwards [H.strip_eq c o hz] with x hx
    rw [line,indicator_of_mem (hx.mpr j)]; rfl
  rw [indicator_of_notMem j]
  apply tendsto_const_nhds.congr'
  filter_upwards [H.strip_eq c o hz] with x hx
  rw [line,indicator_of_notMem (mt hx.mp j)]
end MWZ.OpenEnd
