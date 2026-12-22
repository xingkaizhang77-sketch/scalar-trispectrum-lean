module
public import MWZ.SectorTrees
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The complete past integrals for each tree, before the soft expansion or SK summation. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Window.Split
variable (w : Cutoffs) (θ : ℝ) (p : Model) (k : Mom) (s e δ : ℝ) (q : Bool)
def full : Pick → ℂ
  | .a x y => ∑ a : Signs 2, ∫ t : Times 2, twoBody (ray w θ) (a 0) (a 1) s p.m
      (pair p (a 0) (rates k e δ).1 q (k 0) (k 1) x)
      (pair p (a 1) (rates k e δ).2 (!q) (k 2) (k 3) y) (t 0) (t 1) ∂base (Span.past w.b) 2
  | .b x y => ∑ a : Signs 3, ∫ t, threeBody (ray w θ) (a 0) (a 1) (a 2) s p.m (mag (k 3))
      (pair p (a 0) (rates k e δ).1 q (k 0) (k 1) x)
      (center p (a 1) (rates k e δ).2 (k 2))
      (LogPlane.mix p (a 2) (rates k e δ).2 (!q) (k 3) y) t ∂base (Span.past w.b) 3
  | .c x y false => ∑ a : Signs 4, ∫ t, fourBody (ray w θ) (a 0) (a 1) (a 2) (a 3)
      s p.m (mag (k 1)) (mag (k 3))
      (center p (a 0) (rates k e δ).1 (k 0)) (center p (a 1) (rates k e δ).2 (k 2))
      (LogPlane.mix p (a 2) (rates k e δ).1 q (k 1) x) (LogPlane.mix p (a 3) (rates k e δ).2 (!q) (k 3) y)
      t ∂base (Span.past w.b) 4
  | _ => 0

def sum (S : List Item) :=
  (S.map fun i => full w θ p (i.reroute k) s e δ i.q i.d).sum

variable {k s e δ}
lemma rates_pos (k : Mom) (he : 0<e) (hd : 0≤δ) :
    0 < (rates k e δ).1 ∧ 0 < (rates k e δ).2 := by
  unfold rates Sample.first Sample.last
  split <;> exact ⟨by positivity, by positivity⟩

theorem term (hs : 0<s) (hk : legal k) (he : 0<e) (hd : 0≤δ) (i : Pick) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ d : Bool, Tendsto
      (fun x => LogPlane.graph (path (clip w x) θ d) p k s e δ q i) atBot
      (𝓝 (full w θ p k s e δ q i)) := by
  obtain ⟨l,r⟩ := rates_pos k he hd
  have j := hk 1 (by decide)
  have v := hk 3 (by decide)
  cases i with
  | a X Y =>
    filter_upwards [eventually_all.mpr (fun a : Signs 2 => two w (a 0) (a 1)
      (pair_cost p (a 0) q (k 0) (k 1) X l hs)
      (pair_cost p (a 1) (!q) (k 2) (k 3) Y r hs))] with θ h
    intro d
    simp only [LogPlane.graph,full]
    exact tendsto_finsetSum Finset.univ fun a _ => (h a).2 d
  | b X Y =>
    filter_upwards [eventually_all.mpr (fun a : Signs 3 => three w (a 0) (a 1) (a 2)
      (pair_cost p (a 0) q (k 0) (k 1) X l hs)
      (center_cost p (a 1) (k 2) r hs v)
      (mix_cost p (a 2) (!q) (k 3) Y r v))] with θ h
    intro d
    simp only [LogPlane.graph,full]
    exact tendsto_finsetSum Finset.univ fun a _ => (h a).2 d
  | c X Y Z =>
    cases Z
    · filter_upwards [eventually_all.mpr (fun a : Signs 4 => four w (a 0) (a 1) (a 2) (a 3)
        (center_cost p (a 0) (k 0) l hs j)
        (center_cost p (a 1) (k 2) r hs v)
        (mix_cost p (a 2) q (k 1) X l j)
        (mix_cost p (a 3) (!q) (k 3) Y r v))] with θ h
      intro d
      simp only [LogPlane.graph,full]
      exact tendsto_finsetSum Finset.univ fun a _ => (h a).2 d
    · exact Eventually.of_forall fun _ _ => tendsto_const_nhds
  | _ => exact Eventually.of_forall fun _ _ => tendsto_const_nhds
end MWZ.Sector
