module
public import MWZ.GeneralCluster
public import MWZ.GeneralRotation
/-! No limiting direction is prescribed for the external soft leg or
for any hard leg. Mom slots 0,1,2 are the hard legs in the order used
by Attach.closed, in units of the limiting hard energy sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.General MWZ.ExchangeBox
open MWZ.Triad (ray)

def keep (X : ℝ → Mom) (q : ℝ) (n : ℕ) := if n<3 then X q n else 0

def axis (s : ℝ → Vec) (q : ℝ) : Vec := if mag (s q) = q then s q else ray q

def frame (X : ℝ → Mom) (s : ℝ → Vec) := align (keep X) (axis s)

structure Path (D : Central.Data) (X : ℝ → Mom) (s : ℝ → Vec) : Prop where
  soft : ∀ᶠ q in pos0, mag (s q)=q
  conserved : ∀ᶠ q in pos0, X q 0 + X q 1 + X q 2 + s q = 0
  first : Tendsto (fun q => mag (X q 0)) pos0 (𝓝 (D.y/ExchangeSingle.total D))
  second : Tendsto (fun q => mag (X q 1)) pos0 (𝓝 (D.z/ExchangeSingle.total D))
  third : Tendsto (fun q => mag (X q 2)) pos0 (𝓝 (D.x/ExchangeSingle.total D))

variable {D : Central.Data} {X : ℝ → Mom} {s : ℝ → Vec}

theorem Path.frames (h : Path D X s) :
    Rotated (keep X) (axis s) (frame X s) (D.y/ExchangeSingle.total D)
      (D.z/ExchangeSingle.total D) (D.x/ExchangeSingle.total D) := by
  refine rotation ?_ ?_ h.first h.second h.third
  · intro q hq
    unfold axis
    split
    · assumption
    · exact Triad.radial hq
  · filter_upwards [h.soft,h.conserved] with q a b
    rw [axis,ite_eq_left a]
    exact b

theorem Path.transfer (h : Path D X s) {F : (ℝ → Mom) → ℝ → Prop}
    (same : ∀ A B q, A q=B q → F A q → F B q)
    (all : ∀ K Y, Central.route D K → PhysicalPath Y K → ∀ᶠ q in pos0, F Y q) :
    ∀ᶠ q in pos0, F (frame X s) q := by
  have t := h.frames
  refine compact_transfer D t.close ?_ t.first t.second t.third same all
  intro q n hn
  rw [t.axes,keep,ite_eq_right (not_lt.mpr hn),map_zero]

open MWZ.ExchangeSingle
def sum (D : Central.Data) (p : Model) (Y : ℝ → Mom) :=
  integrated p p.BG Y (D.x/total D) (D.y/total D) (D.z/total D)

open MWZ.ExchangeCharged MWZ.ExchangeSurface
lemma same_point (p : Model) (D : Central.Data) (X Y : ℝ → Mom) (q : ℝ) (eq : X q=Y q) :
    sum D p X q = sum D p Y q := by
  funext e
  simp only [sum,ExchangeSingle.integrated,ExchangeDirect.released,ExchangeDirect.partialD,
    currentB,currentC,ExchangeCharged.integral,ExchangeCarrier.unexpanded,ExchangeCharged.physical,
    sumE,exterior,readE,Function.comp_apply,eq]

end MWZ.GeneralB
