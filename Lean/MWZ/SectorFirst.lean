module
public import MWZ.SectorSoft
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Common past, then inclination, then soft momentum. The reference is the ordered sum and both signed nonlocal powers, independently of any final formula. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Probe
open MWZ.Spectrum (pos0)
variable (p : Model) {k r : ℝ}
  {ι : Type} {l : Filter ι} {E S J : ι → ℝ} (soft : Tendsto S l pos0)
  (limit : ∀ᶠ x in l, 0<E x ∧ E x ≤ 1)
  (rate : Tendsto (fun x => Tilt.rate (S x) (E x)) l (𝓝 0))
  (fresh : ∀ᶠ x in l, 0≤J x)
include soft limit rate fresh in
theorem past_first (hk : 0<k) (hr : 0<r) (u : Bool) (W : ι → Cutoffs) :
    Tendsto (fun v : ι × ℝ =>
      six (W v.1) p k r (E v.1) (J v.1) v.2 (S v.1) u -
      target (W v.1) p k r (E v.1) (J v.1) (S v.1) u)
      (l.curry pos0) (𝓝 0) := by
  apply Spectrum.cascade (extraction p soft limit rate fresh hk hr u W
    (θ:=fun _ => 0) (.of_forall fun _ => rfl))
  filter_upwards [soft.eventually self_mem_nhdsWithin,limit,fresh] with i hi he hd
  apply tendsto_const_nhds.congr'
  filter_upwards [(profile (W i) p k r (mem_Ioi.mp hi) he.1 hd).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))] with θ ht
  simp only [ht]

theorem diagonal (hk : 0<k) (hr : 0<r) (u : Bool) (W : ℝ → Cutoffs) (δ : ℝ) (hd : 0≤δ) :
    Tendsto (fun v : ℝ × ℝ =>
      six (W v.1) p k r (v.1^((1:ℝ)/24)) δ v.2 v.1 u -
      target (W v.1) p k r (v.1^((1:ℝ)/24)) δ v.1 u)
      (pos0.curry pos0) (𝓝 0) := by
  exact past_first p (S:=id) tendsto_id (Switch.positive Tilt.diagonal_rate.1)
    Tilt.diagonal_rate.2 (J:=fun _ => δ) (.of_forall fun _ => hd) hk hr u W

theorem fixed_rate (hk : 0<k) (hr : 0<r) (u : Bool) (W : ℝ → Cutoffs) (δ e : ℝ)
    (hd : 0≤δ) (he : 0<e) (h : e≤1) :
    Tendsto (fun v : ℝ × ℝ =>
      six (W v.1) p k r e δ v.2 v.1 u - target (W v.1) p k r e δ v.1 u)
      (pos0.curry pos0) (𝓝 0) := by
  have t : Tendsto (fun x => Tilt.rate x e) pos0 (𝓝 0) := by
    have y : Tendsto (fun x : ℝ => x) pos0 (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Tilt.rate,zero_pow (by decide : 2 ≠ 0),zero_div] using (y.pow 2).div_const (e^23)
  exact past_first p (S:=id) tendsto_id (E:=fun _ => e) (.of_forall fun _ => ⟨he,h⟩)
    t (J:=fun _ => δ) (.of_forall fun _ => hd) hk hr u W
end MWZ.Sector
