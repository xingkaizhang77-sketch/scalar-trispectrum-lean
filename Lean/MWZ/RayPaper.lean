module
public import MWZ.RayZero
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The real common switch is absent from every input. The relative hard-side switch is still sent to zero last. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Spectrum MWZ.Probe
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h x δ : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (hd : 0<δ) (hx : 0<x)
def input (θ : ℝ) (p : Model) (k r s δ x : ℝ) (z : Bool) (h : ℝ) :=
  result (frame (-1) (h*x)) θ p k (r/h) s (δ/h) z
def localRead (θ : ℝ) (p : Model) (k r s δ h : ℝ) :=
  limUnder pos0 (fun x => Join.rebuild p (input θ p k r s δ x false) h)
def farRead (θ : ℝ) (p : Model) (k r s δ h : ℝ) :=
  limUnder pos0 (fun x => input θ p k r s δ x true h)
def reading (θ : ℝ) (p : Model) (k r s h δ : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * localRead θ p k r s δ h + farRead θ p k r s δ h
def total (θ : ℝ) (p : Model) (k r s h : ℝ) :=
  limUnder pos0 (reading θ p k r s h)

include ht hp hk hs
include hh kr hd hx in
lemma agrees (u : h*x ≤ 1) (z : Bool) :
    input θ p k r s δ x z h = Tie.input p k r s δ x z h := by
  have t : -1 ≤ (frame (-1) (h*x)).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<h*x from ⟨by norm_num,mul_pos hh hx⟩)]
    exact neg_le_neg u
  exact recovers _ t ht p hp hk kr hs (div_pos hd hh) z

include hr hd in
lemma near_read (h : ℝ) : localRead θ p k r s δ h = Tie.localRead p k r s δ h := by
  have e : (fun x => Join.rebuild p (input θ p k r s δ x false) h) =ᶠ[pos0]
      fun x => Join.rebuild p (Tie.input p k r s δ x false) h := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have t : 0<x := hx
    apply Sample.rebuild_congr
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk),Ioo_mem_nhdsGT (one_div_pos.mpr t)] with u hu hv
    have a : k<r/u := (lt_div_iff₀ hu.1).mpr ((mul_comm k u).trans_lt ((lt_div_iff₀ hk).mp hu.2))
    exact agrees ht p hp hk hs hu.1 a hd t ((lt_div_iff₀ t).mp hv.2).le false
  unfold localRead Tie.localRead limUnder
  rw [Filter.map_congr e]

include hh kr
include hd in
lemma far_read : farRead θ p k r s δ h = Tie.farRead p k r s δ h := by
  have e : (fun x => input θ p k r s δ x true h) =ᶠ[pos0]
      fun x => Tie.input p k r s δ x true h := by
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hh)] with x hx
    exact agrees ht p hp hk hs hh kr hd hx.1
      ((mul_comm h x).trans_le ((lt_div_iff₀ hh).mp hx.2).le) true
  unfold farRead Tie.farRead limUnder
  rw [Filter.map_congr e]

include hr
theorem compare_total (ha : p.α≠0) :
    Tendsto (reading θ p k r s h) pos0 (𝓝 (Tie.total p k r s h)) := by
  have d := Tie.total_limit p hp hk hr hs hh kr ha
  rw [Tie.total,d.limUnder_eq]
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [reading,near_read ht p hp hk hr hs hd,far_read ht p hp hk hs hh kr hd]

theorem paper (ha : p.α≠0) :
    total θ p k r s h = Tie.printed p k r s h -
      Trace.harmonics p (Span.change (Geometry.quad k r 0) h) := by
  rw [total,(compare_total ht p hp hk hr hs hh kr ha).limUnder_eq,Tie.paper p hp hk hr hs hh kr ha]

end MWZ.Pure
