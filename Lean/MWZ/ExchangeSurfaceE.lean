module
public import MWZ.ExchangeSurfaceECombine
public import MWZ.ExchangeSurfaceFinal

/-! B(e) on all three placements. Both heavy directions have the same
coefficient as in the Appendix-B integral on the limiting triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum MWZ.ExchangeAbel
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u₀ : Wave}
  {K : Mom} {r t u v : ℝ} {X : ℝ → Mom}
  (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include h hp ha hv

theorem ordered_E (sh : Shape K r t u) (hx : r<t+u) (m : PhysicalPath X K) :
    OrderedE p (f 0) K X v r t u := by
  let V := BD.Schlafli.vacuum sh.pr (nz hv)
  exact ordered_E_of h hp ha hv sh m V rfl (joint hp ha sh hx V rfl hv)

theorem all_E (k : Triplet K r t u) (hs : r+t+u=1)
    (ar : 2*r<1) (at' : 2*t<1) (au : 2*u<1) (m : PhysicalPath X K) :
    AllE p (f 0) K X v r t u := by
  exact all_E_of (ordered_E h hp ha hv k.R (by linarith) m)
    (ordered_E h hp ha hv k.T (by linarith) m.rotate)
    (ordered_E h hp ha hv k.U (by linarith) m.rotate.rotate)

end MWZ.ExchangeSurface
