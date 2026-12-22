module
public import MWZ.WedgeTestLimit
/-! No harmonic survives the residual integral at any fixed reference endpoint. This fact is proved from the ordered integrals. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {s d D : ℝ} (H : Family Y X s d D)
  (hp : 0<p.l) (he : 0<e)
include H hp he

theorem remainder :
    let K := sortedMom (X 0)
    Tendsto (fun h : ℝ => (remaining w p K (Trace.pos H 0) (Trace.pos H 1) e h -
      (h:ℂ)^3 * Tilt.leading p K w e) / (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0) := by
  intro K
  have r := fixed_limit w p (Trace.pos H 2) (Trace.pos H 3) he
    (continuous p K (Trace.pos H 1) (Trace.aligned H).1.1 (Surface.early H) hp w.ha) rfl
  have k := (Join.expand w p H hp he).sub r
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change (_ - Join.profile w p K e h) - (_ - Join.profile w p K e h) = _
  rw [sub_sub_sub_cancel_right,← sub_div,← raw_eq w p K (Trace.pos H 0) (Trace.pos H 1)
    (Trace.pos H 2) (Trace.pos H 3) (Trace.aligned H).1.1 (mem_Ioi.mp hh)]
  congr 1
  abel

lemma silent (r : ℝ) :
    let K := sortedMom (X 0)
    Tendsto (Join.measured p r (remaining w p K (Trace.pos H 0) (Trace.pos H 1) e))
      pos0 (𝓝 0) := by
  intro K
  have t := extract p 0 r (remaining w p K (Trace.pos H 0) (Trace.pos H 1) e)
    (Tilt.leading p K w e) (by simpa only [synthesis,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      sub_zero] using remainder w p H hp he)
  simpa only [group,Pi.zero_apply,ite_self,Finset.sum_const_zero] using t

end MWZ.Wedge
