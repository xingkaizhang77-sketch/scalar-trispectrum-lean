module
public import MWZ.ExchangeSingleWave
public import MWZ.ExchangePinchRead
public import MWZ.ExchangeSurfaceE
public import MWZ.ExchangeSurfaceCWick
/-! The full Appendix-B tree signal at fixed nonzero external momentum
followed by soft extraction. The comparison is with the explicit compact
quadrature, for both signs, before any large-parameter limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSingle
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.ExchangeBox MWZ.ExchangeCharged MWZ.ExchangeSurface Clock.Bulk.SK
open MWZ.Attach (cycle)
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)

include h hp ha

lemma actual (sh : Attach.Shape K r t i) (x : PhysicalPath X K)
    (hr : r<t+i) (ht : t<r+i) (hi : i<r+t) (hv : (-v)^2=p.m^2) :
    Aligned p (f 0) K X r t (-v) := by
  let V := BD.Schlafli.vacuum sh.pu (Attach.nz hv)
  apply align h hp ha sh x hr ht hv V rfl
  · exact ExchangePinch.read hp ha false sh.pr sh.pt (hard1 sh) (by rwa [sh.U]) hv
  · exact ExchangePinch.read hp ha true sh.pr sh.pt (hard1 sh) (by rwa [sh.U]) hv
  · exact pinched hp ha sh.pr sh.pt sh.pu hi sh.U V rfl hv
  · exact ExchangePinch.read hp ha true sh.pt sh.pr (hard1 sh) (by rwa [sh.U]) hv
  exact pinched hp ha sh.pt sh.pr sh.pu (by rwa [add_comm]) sh.U V rfl hv

theorem place (k : Attach.Triplet K r t i) (x : PhysicalPath X K)
    (hs : r+t+i=1) (ar : 2*r<1) (at' : 2*t<1) (au : 2*i<1) (hv : (-v)^2=p.m^2) :
    Placed p (f 0) K X r t i v :=
  combine h hp ha k hv hs ar at' au
    (ExchangeDirect.physicalD_order h hp ha hv (prepared hp ha) k hs x)
    (all_E h hp ha hv k hs ar at' au x)
    (actual h hp ha k.R x (by linarith) (by linarith) (by linarith) hv)
    (actual h hp ha k.T x.rotate (by linarith) (by linarith) (by linarith) hv)
    (actual h hp ha k.U x.rotate.rotate (by linarith) (by linarith) (by linarith) hv)

structure Combined (D : Central.Data) (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) : Prop where
  first : CEquals p B X
  second : CEquals p B (cycle ∘ X)
  third : CEquals p B (cycle ∘ cycle ∘ X)
  placed : ∀ v : ℝ, (-v)^2=p.m^2 →
    Placed p B K X (D.x/total D) (D.y/total D) (D.z/total D) v
  soft : Tendsto (fun q => observable D p B X q - target D p q) pos0 (𝓝 0)

theorem combined (D : Central.Data) (k : Central.route D K) (x : PhysicalPath X K) :
    Combined D p (f 0) K X := by
  obtain ⟨_,_,_,hs⟩ := hard_ratios D.hx D.hy D.hz
  have j (v : ℝ) (hv : (-v)^2=p.m^2) := place h hp ha k.1 x hs D.ax D.ay D.az hv
  exact ⟨cEquals h hp ha k.1.R x,cEquals h hp ha k.1.T x.rotate,
    cEquals h hp ha k.1.U x.rotate.rotate,j,restore D p _ _ _ j⟩

end MWZ.ExchangeSingle
