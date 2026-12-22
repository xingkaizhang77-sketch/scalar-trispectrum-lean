module
public import MWZ.ReturnRatio
/-! Read the field-change difference from its starting integral. Only the later end is already in coefficient form. Compare the two complex frequencies separately. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe

def stage (t : ℝ) : Cutoffs :=
  if h : t < 0 then restrictTo (-1) t (by norm_num) h
  else restrictTo (-1) (-1) (by norm_num) (by norm_num)

theorem stage_limit : Tendsto (fun t => (stage t).b) future future := by
  apply tendsto_id.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t=(stage t).b
  rw [stage,dite_eq_left (mem_Iio.mp ht)]
  rfl

variable (p : Model) (S : Schedule) (K : Mom) (u : Bool)

def measured :=
  limUnder future (fun t => limUnder atBot
    (fun x => Join.packet p u (block p S (K 1) (stage t) x))) * later p K u

def ratioTerm := cost p / Δ (index p.m u) * measured p S K u

variable (h1 : 0<mag (K 1)) (h3 : 0<mag (K 3)) (hl : 0<p.l)
include h1 hl
theorem match_change : measured p S K u = adjustment p K u := by
  unfold measured adjustment
  rw [((unequal p S h1 hl u).late stage_limit).limUnder_eq]

include h3
theorem measured_mode : ratioTerm p S K u = Trace.mode p K u := by
  rw [ratioTerm,match_change p S K u h1 hl,div_mul_eq_mul_div,←ratio p K u h1 h3]
  exact mul_div_cancel_left₀ _ (delta_ne _)

theorem mismatch (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1) :
    Cross.amplitudes p K false u + measured p S K u ≠
      Join.packet p u (Moving.out p (K 1) false) * later p K u := by
  intro g
  have r := reduced p K u h1 h3
  rw [←g,add_sub_cancel_left,match_change p S K u h1 hl] at r
  exact distinct p K u h1 h3 hl ha hc hn r.symm

def readout :=
  ∑ d : Bool, (ratioTerm p S K d + conj (ratioTerm p S K d))

theorem identity : readout p S K = Trace.harmonics p K := by
  unfold readout Trace.harmonics
  apply Finset.sum_congr rfl
  intro d _
  rw [measured_mode p S K d h1 h3 hl]

omit h1 h3 in
theorem scan {k r s h : ℝ} (ht : Allowed θ θ) (hk : 0<k) (hr : 0<r)
    (hs : 0<s) (hh : 0<h) (kr : k<r/h) (ha : p.α≠0) :
    Cross.waveform θ p k r s h + readout p S (Span.change (Geometry.quad k r 0) h) =
      Tie.printed p k r s h := by
  obtain ⟨i,_,_,_,j,_⟩ := Tie.quad hk hr
  rw [Cross.paper ht p hl hk hr hs hh kr ha,identity p S (Span.change (Geometry.quad k r 0) h) i (Mean.pos hh j) hl, sub_add_cancel]
end MWZ.Return
