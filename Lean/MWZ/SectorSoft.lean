module
public import MWZ.SectorUniform
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Remove the common past cutoff before taking the soft limit. No interchange based on pointwise convergence. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Probe
open MWZ.Spectrum (pos0)
variable (w : Cutoffs) (p : Model) {k r s e δ : ℝ}
def target (w : Cutoffs) (p : Model) (k r e δ s : ℝ) (u : Bool) :=
  limUnder atBot (fun x => leading (clip w x) p k r e δ s u)

lemma exists_target (hk : 0<k) (hr : 0<r) (hs : 0<s) (he : 0<e) (h : e≤1) (hd : 0≤δ)
    (u : Bool) :
    Tendsto (fun x => leading (clip w x) p k r e δ s u) atBot (𝓝 (target w p k r e δ s u)) := by
  apply cauchy
  intro ε hε
  have t := shrinking p.m (Action.mu_pos p.principal) hs
  have f := (tendsto_nhdsWithin_iff.mp t).1
  have a : Tendsto (fun i => Tilt.rate (shrink p.m s i) e) atTop (𝓝 0) := by
    simpa only [Tilt.rate,zero_pow (by decide : 2 ≠ 0),zero_div] using (f.pow 2).div_const (e^23)
  obtain ⟨i,v⟩ := (uniform p t (E:=fun _ => e) (J:=fun _ => δ)
    (.of_forall fun _ => ⟨he,h⟩) a (.of_forall fun _ => hd) hk hr u hε).exists
  refine ⟨_,_,(six_samples w p k r (smaller p.m hs i) he hd).self_of_nhds u,fun x => ?_⟩
  have j := v (clip w x)
  rw [turns p (clip w x) u hs i] at j
  exact j

variable {ι : Type} {l : Filter ι} {E S J : ι → ℝ} (soft : Tendsto S l pos0)
  (limit : ∀ᶠ x in l, 0<E x ∧ E x ≤ 1)
  (rate : Tendsto (fun x => Tilt.rate (S x) (E x)) l (𝓝 0))
  (fresh : ∀ᶠ x in l, 0≤J x)
include soft limit rate fresh in
theorem extraction (hk : 0<k) (hr : 0<r) (u : Bool) (W : ι → Cutoffs)
    {θ : ι → ℝ} (angle : ∀ᶠ i in l, six (W i) p k r (E i) (J i) (θ i) (S i) =
      six (W i) p k r (E i) (J i) 0 (S i)) :
    Tendsto (fun i => six (W i) p k r (E i) (J i) (θ i) (S i) u -
      target (W i) p k r (E i) (J i) (S i) u) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [soft.eventually self_mem_nhdsWithin,limit,fresh,angle,
    uniform p soft limit rate fresh hk hr u (half_pos hε)] with i hi he hd hθ h
  rw [hθ,dist_zero_right,← dist_eq_norm]
  have x := (six_samples (W i) p k r (mem_Ioi.mp hi) he.1 hd).self_of_nhds u
  have y := exists_target (W i) p hk hr (mem_Ioi.mp hi) he.1 he.2 hd u
  exact lt_of_le_of_lt (le_of_tendsto (x.dist y)
    (Eventually.of_forall fun v => (h (clip (W i) v)).le)) (half_lt_self hε)
end MWZ.Sector
