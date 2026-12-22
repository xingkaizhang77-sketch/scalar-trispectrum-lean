module
public import MWZ.RaySelect
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Physical inputs start from finite contours with no common real switch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Probe MWZ.Moving MWZ.Spectrum
variable (w : Cutoffs) {θ : ℝ} (h : Allowed θ θ) (p : Model) {k r s δ : ℝ}
  (hk : 0<k) (hr : 0<r) (hs : 0<s) (hd : 0≤δ)

def data (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ x : ℝ) :=
  LogPlane.channel (ray (clip w x) θ) p (Geometry.quad k r s) s 0 δ collapsed

def group (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ x : ℝ) :=
  Probe.samples p.m s (fun t => data w θ p k r t δ x)

def read (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ : ℝ) (z : Bool) (n : ℕ) (x : ℝ) :=
  let t := shrink p.m s n
  (group w θ p k r t δ x + (if z then -1 else 1)*group w θ p k r (shift p.m t) δ x)/2

def raw (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ : ℝ) (z : Bool) (n : ℕ) :=
  limUnder atBot (read w θ p k r s δ z n)

include h hk hr hd
theorem first_three : ∀ᶠ t in pos0, Tendsto (group w θ p k r t δ) atBot
    (𝓝 (Sector.triple w p k r 0 δ θ t)) := by
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := physical hk hr
  filter_upwards [self_mem_nhdsWithin,u,t.eventually u,(t.comp t).eventually u] with v hv x y z
  have j {a : ℝ} (ha : 0<a) (q : Fits (Geometry.quad k r a) a) :=
    limit w p (Action.mu_pos p.principal).ne' ha q h (le_refl 0) hd
  have g : 0<v := hv
  exact (((j (Probe.pos p.m (Probe.pos p.m g)) z).sub ((j (Probe.pos p.m g) y).const_mul
    ((gain p.m:ℂ)^2+(gain p.m:ℂ)^4))).add
    ((j g x).const_mul ((gain p.m:ℂ)^6))).div_const (Probe.den p.m)

include hs
theorem initial (z : Bool) :
    ∀ᶠ n in atTop, Tendsto (read w θ p k r s δ z n) atBot (𝓝 (fixedAt w θ p k r s δ z n)) := by
  have t := shrinking p.m (Action.mu_pos p.principal) hs
  have j := first_three w h p hk hr hd
  filter_upwards [t.eventually j,t.eventually ((Probe.scale p.m).eventually j)] with n a b
  exact (a.add (b.const_mul (if z then (-1:ℂ) else 1))).div_const 2

theorem at_ray (z : Bool) :
    raw w θ p k r s δ z =ᶠ[atTop] fixedAt w θ p k r s δ z :=
  (initial w h p hk hr hs hd z).mono (fun _ j => j.limUnder_eq)

end MWZ.Pure
