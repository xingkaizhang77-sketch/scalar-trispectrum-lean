module
public import MWZ.RayPast
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The angular inequalities hold on a punctured neighborhood of the physical soft limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Window.Split MWZ.Probe
variable {k u s : ℝ}
lemma quad (hk : 0<k) (hu : 0<u) (hs : 0<s) (h : 3*s < min k u) :
    Fits (Geometry.quad k u s) s := by
  obtain ⟨a,b,c,d⟩ := Geometry.lengths hk hu (s:=s) ⟨hs.le,by linarith⟩
  have L : legal (Geometry.quad k u s) := by
    intro n hn
    interval_cases n <;> simp [Geometry.quad,Link.mom,a,b,c,d,hk,hu]
  refine ⟨L,fun i hi => ⟨reroute hi L,?_,?_⟩⟩
  all_goals
    have j := (Window.Late.routes i hi).1
    have q := lt_min_iff.mp h
    rcases i with ⟨r,Q,X⟩
    simp only [Window.plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
      List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Item.reroute,Geometry.quad,Link.mom,List.getD,a,b,c,d] <;> linarith [q.1,q.2]

lemma physical (hk : 0<k) (hu : 0<u) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Fits (Geometry.quad k u s) s := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < min k u/3 by positivity))] with s hs h
  exact quad hk hu hs (by change s<min k u/3 at h;linarith)
end MWZ.Pure
