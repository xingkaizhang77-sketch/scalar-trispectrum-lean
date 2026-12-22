module
public import MWZ.RayTrees
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Joint limits for the full collapsed family of graphs, with a soft internal line. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Window.Split

structure Room (k : Mom) (s : ℝ) : Prop where
  legs : legal k
  first : 3*(s+mag (k 1)) < 4*mag (k 0)
  second : 3*(s+mag (k 3)) < 4*mag (k 2)
def Fits (k : Mom) (s : ℝ) := legal k ∧ ∀ i ∈ collapsed, Room (i.reroute k) s
variable (w : Cutoffs) {θ φ : ℝ} (h : Allowed θ φ) (p : Model) {k : Mom} {s e δ : ℝ} (q : Bool)

lemma rates_nn (k : Mom) (he : 0≤e) (hd : 0≤δ) :
    0 ≤ (rates k e δ).1 ∧ 0 ≤ (rates k e δ).2 := by
  unfold rates Sample.first Sample.last
  split <;> exact ⟨by positivity, by positivity⟩

include h
theorem term (hm : p.m≠0) (hs : 0<s) (hk : Room k s) (he : 0≤e) (hd : 0≤δ) (i : Pick) :
    Tendsto (fun x => LogPlane.graph (curve (clip w x) θ φ) p k s e δ q i) atBot
      (𝓝 (full w θ p k s e δ q i)) := by
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨l,r⟩ := rates_nn k he hd
  have u := hk.legs 0 (by decide)
  have j := hk.legs 1 (by decide)
  have z := hk.legs 2 (by decide)
  have v := hk.legs 3 (by decide)
  have f : 3*s < 4*(mag (k 0)+mag (k 1)) := by linarith [hk.first]
  have g : 3*s < 4*(mag (k 2)+mag (k 3)) := by linarith [hk.second]
  cases i with
  | a X Y =>
    simp only [LogPlane.graph,Sector.full]
    exact tendsto_finsetSum Finset.univ fun a _ => (two h hA w (a 0) (a 1) hm hs P
      (left h hA p (a 0) q l u j X f) (left h hA p (a 1) (!q) r z v Y g)).2
  | b X Y =>
    simp only [LogPlane.graph,Sector.full]
    exact tendsto_finsetSum Finset.univ fun a _ => (three h hA w (a 0) (a 1) (a 2) hm hs v P
      (left h hA p (a 0) q l u j X f) (mid h hA p (a 1) r z hk.second)
      (last h hA p (a 2) (!q) r v Y)).2
  | c X Y Z =>
    cases Z
    · simp only [LogPlane.graph,Sector.full]
      exact tendsto_finsetSum Finset.univ fun a _ => (four h hA w (a 0) (a 1) (a 2) (a 3) hm hs j v P
        (mid h hA p (a 0) l u hk.first) (mid h hA p (a 1) r z hk.second)
        (last h hA p (a 2) q l j X) (last h hA p (a 3) (!q) r v Y)).2
    · exact tendsto_const_nhds
  | _ => exact tendsto_const_nhds

theorem all_terms (hm : p.m≠0) (hs : 0<s) (hk : Fits k s) (he : 0≤e) (hd : 0≤δ)
    {S : List Item} (hS : S ⊆ collapsed) :
    Tendsto (fun x => LogPlane.channel (curve (clip w x) θ φ) p k s e δ S) atBot
      (𝓝 (Sector.sum w θ p k s e δ S)) := by
  induction S with
  | nil => simp only [LogPlane.channel,Sector.sum,List.map_nil,List.sum_nil]; exact tendsto_const_nhds
  | cons i S ih =>
    have j := List.cons_subset.mp hS
    simp only [LogPlane.channel,Sector.sum,List.map_cons,List.sum_cons]
    exact (term w h p i.q hm hs (hk.2 _ j.1) he hd i.d).add (ih j.2)

end MWZ.Pure
