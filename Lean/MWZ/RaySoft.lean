module
public import MWZ.RayStart
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Direct reconstruction of both readings using one fixed positive angle. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Probe MWZ.Moving MWZ.Spectrum
variable (w : Cutoffs) (hb : -1 ≤ w.b) {θ : ℝ} (h : Allowed θ θ) (p : Model)
  (hp : 0<p.l) {k r s δ : ℝ} (hk : 0<k) (kr : k<r) (hs : 0<s) (hd : 0<δ)
def result (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ : ℝ) (z : Bool) :=
  limUnder atTop (raw w θ p k r s δ z)

lemma uncurry {f : ℕ → ℂ} {a : ℂ} (v : Tendsto (fun x => f x.1) Tie.pathFilter (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_forall_eventually_mem] at v ⊢
  intro t ht
  have x := v t ht
  rw [Tie.pathFilter,eventually_curry_iff] at x
  exact x.mono fun _ y => y.exists.choose_spec

include hb hp hk kr hs hd
lemma reference (z : Bool) : Tendsto (Tie.sampleAt w p k r s δ z) Tie.pathFilter
    (𝓝 (limUnder Tie.pathFilter (Tie.sampleAt w p k r s δ z))) := by
  have := Tie.well
  have t := Tie.joint w hb p hp hk kr hs hd
  rw [nhds_prod_eq] at t
  cases z
  · rw [t.fst.limUnder_eq]; exact t.fst
  · rw [t.snd.limUnder_eq]; exact t.snd

include h
theorem soft (z : Bool) :
    Tendsto (raw w θ p k r s δ z) atTop
      (𝓝 (limUnder Tie.pathFilter (Tie.sampleAt w p k r s δ z))) := by
  apply Tendsto.congr' (at_ray w h p hk (hk.trans kr) hs hd.le z).symm
  apply uncurry
  have v := (reference w hb p hp hk kr hs hd z).sub (cost_zero w p hk (hk.trans kr) h hs hd.le z)
  simpa only [sub_zero,sub_sub_cancel] using v

theorem recovers (z : Bool) :
    result w θ p k r s δ z = limUnder Tie.pathFilter (Tie.sampleAt w p k r s δ z) :=
  (soft w hb h p hp hk kr hs hd z).limUnder_eq
end MWZ.Pure
