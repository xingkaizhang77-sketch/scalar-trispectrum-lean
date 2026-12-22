module
public import MWZ.ExchangeDirectMove
public import MWZ.ExchangeDirectFP

/-! The fixed-soft-momentum finite part of the actual direct Wick
contribution and its placement in the hard sum of Appendix B.
The past Abel parameter is still positive at the soft measurement. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r y z v e : ℝ} {X : ℝ → Mom}

def original (p : Model) (B : ℂ) (K : Mom) (e q x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) *
    (Boxes.dTerm p B K ![false] ![x] q + Boxes.dTerm p B K ![true] ![x] q)

def constantAt (K : Mom) := N (mag (K 0)) (mag (K 1)) (mag (K 2))

def partialD (p : Model) (B : ℂ) (X : ℝ → Mom) (e q : ℝ) :=
  subtract p (original p B (X q) e q) (constantAt (X q)) q

def released (p : Model) (B : ℂ) (X : ℝ → Mom) (e q : ℝ) :=
  limUnder Tilt.ends (partialD p B X e q)

def AtD (p : Model) (B : ℂ) (K : Mom) (v r y z : ℝ) (X : ℝ → Mom) : Prop :=
  ∀ e : ℝ, 0<e →
  (∀ᶠ q in pos0, Tendsto (partialD p B X e q) Tilt.ends (𝓝 (released p B X e q))) ∧
  (∀ᶠ q in pos0, released p B X e q =
    measured p B X e q - constantAt (X q) * ExchangeReference.readout p q) ∧
  Tendsto (Triad.sample v (released p B X e)) pos0 (𝓝 (coefficient p B K v e)) ∧
  Tendsto (SK.observation (placedD p B K v r y z) e) pos0
    (𝓝 (SK.Triangle.norm r y z * coefficient p B K v e))

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include h hp ha hv
theorem fullD (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) :
    AtD p (f 0) K v r y z X := by
  intro e he
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  obtain ⟨int,err⟩ := replace h hp ha he k hX
  have compare₀ := (compare h hp ha hv he k (fun _ => K) (.of_forall fun _ => k)).2
  have read : Tendsto (Triad.sample v (measured p (f 0) X e)) pos0
      (𝓝 (coefficient p (f 0) K v e)) := by
    have z := (sample_zero n err).add compare₀
    rw [zero_add] at z
    exact z.congr fun _ => by simp only [Triad.sample]; ring
  have w : ∀ᶠ q in pos0, Tendsto (partialD p (f 0) X e q) Tilt.ends
      (𝓝 (measured p (f 0) X e q - constantAt (X q) * ExchangeReference.readout p q)) := by
    filter_upwards [int,self_mem_nhdsWithin] with q i hq
    exact release (W := original p (f 0) (X q) e q) (L := constantAt (X q)) hp ha hq i
  have s := w.mono (fun _ z => z.limUnder_eq)
  refine ⟨w.mono (fun _ z => by rw [released,z.limUnder_eq]; exact z),s,?_,
    placed h hp ha hv he k⟩
  apply (restore hp ha n (bounds k hX).1 read).congr'
  filter_upwards [s,(Spectrum.shrink (show 0<dilation v from Real.exp_pos _)).eventually s]
    with q q₁ q₂
  rw [Triad.sample,Triad.sample,released,released,q₁,q₂]
  rfl

def Placed (p : Model) (B : ℂ) (K : Mom) (v r y z : ℝ) (X : ℝ → Mom) : Prop :=
  let J := cycle (cycle K)
  let Y := fun q => cycle (cycle (X q))
  AtD p B J v r y z Y ∧
  Tendsto (fun e => SK.Triangle.norm r y z * coefficient p B J v e)
    pos0 (𝓝 (Triad.factor p v * Q (p.l+v) r y z))

theorem physicalD (k : Triplet K r y z) (hs : r+y+z=1)
    (path : ExchangeBox.PhysicalPath X K) : Placed p (f 0) K v r y z X :=
  ⟨fullD h hp ha hv (on_cycle k) path.rotate.rotate.1,abel h hp ha hv k hs⟩

end MWZ.ExchangeDirect
