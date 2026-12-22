module
public import MWZ.RayAngle
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Comparison with the printed formula at finite parameters and at leading large order. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Probe
open Clock.Paper
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (ha : p.α≠0)
include ht hk hr hs hh kr ha
include hp in
theorem shore :
    total θ p k r s h = Shore.total p k r s h := by
  rw [paper ht p hp hk hr hs hh kr ha,Shore.paper p hp hk hr hs hh kr ha]

include hp in
theorem interior (hc : 0<p.c) (hn : p.c<1) :
    let K := Span.change (Geometry.quad k r 0) h
    total θ p k r s h = Tie.printed p k r s h -
      Spectrum.oscillation K p.α p.Λ p.c p.l p.m ∧
    ∀ u : Bool, Trace.mode p K u ≠ 0 := by
  rw [shore ht p hp hk hr hs hh kr ha]
  exact Shore.interior p hp hk hr hs hh kr ha hc hn

include hp in
theorem endpoints (hc : p.c=0 ∨ p.c=1) :
    total θ p k r s h = Tie.printed p k r s h := by
  rw [shore ht p hp hk hr hs hh kr ha,Shore.endpoints p hp hk hr hs hh kr ha hc]

theorem large (hl : p.m<p.l) :
    Tendsto (fun n : ℝ => (n:ℂ) * (total θ (Surface.ray p n) k r s h -
      TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r/h+r/h) (k*k*(r/h)*(r/h))))
      atTop (𝓝 0) := by
  apply (Shore.large p hk hr hs hh kr ha hl).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  obtain ⟨A,_,_,L,_⟩ := Surface.values p hn
  have f : (Surface.ray p n).α ≠ 0 := A.symm ▸ ha
  have u : 0<p.m := Action.mu_pos p.principal
  rw [shore ht (Surface.ray p n) (L.symm ▸ mul_pos hn (u.trans hl)) hk hr hs hh kr f]

end MWZ.Pure
