module
public import MWZ.RawPhysical
/-! The large-parameter limit of the very same subtracted vertex integrals. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Spectrum
open MWZ.Surface (ray)
include H in
theorem large (ha : p.α ≠ 0) (hr : p.m<p.l) {s : ℝ} (hs : 0<s) :
    let K := X 0
    let k := mag (K 1)
    let r := mag (K 3)
    Tendsto (fun x : ℝ × ℝ × ℝ => (x.1:ℂ) *
      (simultaneous (kept (ray p x.1) s K) x.2.1 x.2.2 -
       TeX.collapsedWave p.α p.Λ p.c (x.1*p.l) (x.1*p.m) (k+k) (r+r) (k*k*r*r)))
      ((atTop : Filter ℝ).curry (pos0.curry pos0)) (𝓝 0) := by
  intro K k r
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have m : 0<p.m := Action.mu_pos p.principal
  apply Spectrum.cascade (Spectrum.comparison (sortedMom K) (Trace.pos H 1) (Trace.pos H 3)
    p.α p.c p.scale_pos m hr b b c c hs)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n h
  obtain ⟨A,B,C,L,M⟩ := Surface.values p h
  have v : (ray p n).α ≠ 0 := A.symm ▸ ha
  have t := Spectrum.iterated (four_read (ray p n) H (L.symm ▸ mul_pos h (m.trans hr)) v hs).2.limit
  rw [Moving.paper,Spectrum.restore _ _ v,A,B,C,L,M] at t
  exact (t.sub_const _).const_mul _
end MWZ.Common
