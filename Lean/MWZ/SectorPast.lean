module
public import MWZ.SectorGraphs
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Past endpoint removed at fixed nonzero soft momentum. The sum does not depend on the inclination near zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {k : Mom} {s e δ : ℝ}
theorem joints (hs : 0<s) (hk : legal k) (he : 0<e) (hd : 0≤δ)
    {S : List Item} (hS : S ⊆ collapsed) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ d : Bool, Tendsto
      (fun x => LogPlane.channel (path (clip w x) θ d) p k s e δ S) atBot
      (𝓝 (sum w θ p k s e δ S)) := by
  induction S with
  | nil => simp only [LogPlane.channel,sum,List.map_nil,List.sum_nil]; exact .of_forall fun _ _ => tendsto_const_nhds
  | cons i S ih =>
    have h := List.cons_subset.mp hS
    filter_upwards [term w p i.q hs (reroute h.1 hk) he hd i.d,ih h.2] with θ f g
    intro d
    simp only [LogPlane.channel,sum,List.map_cons,List.sum_cons]
    exact (f d).add (g d)

def start (w : Cutoffs) (p : Model) (k : Mom) (s e δ : ℝ) (x : ℝ) :=
  Sample.channel p k (BD.Schlafli.mode s p.m) e δ collapsed (clip w x)

theorem approach (hs : 0<s) (hk : legal k) (he : 0<e) (hd : 0≤δ) :
    ∀ᶠ θ : ℝ in 𝓝 0,
      Tendsto (start w p k s e δ) atBot (𝓝 (sum w θ p k s e δ collapsed)) ∧
      Tendsto (fun x => LogPlane.channel (ray (clip w x) θ) p k s e δ collapsed)
        atBot (𝓝 (sum w θ p k s e δ collapsed)) := by
  filter_upwards [joints w p hs hk he hd (S:=collapsed) (fun _ h => h)] with θ t
  refine ⟨(t true).congr' ?_,t false⟩
  exact Eventually.of_forall fun x => LogPlane.finite _ p k e δ (anchors (clip w x) θ) hs hk

theorem real_limit (hs : 0<s) (hk : legal k) (he : 0<e) (hd : 0≤δ) :
    Tendsto (start w p k s e δ) atBot (𝓝 (sum w 0 p k s e δ collapsed)) :=
  ((approach w p hs hk he hd).self_of_nhds).1

theorem same (hs : 0<s) (hk : legal k) (he : 0<e) (hd : 0≤δ) :
    ∀ᶠ θ : ℝ in 𝓝 0, sum w θ p k s e δ collapsed = sum w 0 p k s e δ collapsed := by
  filter_upwards [approach w p hs hk he hd] with θ h
  exact tendsto_nhds_unique h.1 (real_limit w p hs hk he hd)
end MWZ.Sector
