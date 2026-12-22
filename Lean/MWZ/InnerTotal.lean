module
public import MWZ.InnerPast
/-! Fixed-ratio endpoint limit after both analytic powers have been isolated. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {a : ℝ}
variable {K : Mom} (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (hk : 0<mag (K 2))
    (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    (ha : a<0) (he : 0<e) (he' : e≤1)

include hk hl al ha he he' in
theorem remainder :
    finishes (fun x => (remaining (W a x.2) p K hi hj e x.1 -
        (x.1:ℂ)^3 * Tilt.leading p K (W a x.2) e - Even.strip p K a e x.2 x.1) /
        (x.1:ℂ)^(9/2:ℂ)) := by
  have d := combined fun q =>
    (combined fun z => piece_limit p q hi hj hk hl ha al he he' z).add
      ((rest p q hi hj hk hl ha al he he').scale (Mean.cycle p q))
  apply d.congr
  filter_upwards [start] with x hx
  have x' := hx.1
  have h : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr x'.ne'))
  rw [sub_div _ (Even.strip _ _ _ _ _ _),Even.strip,dite_eq_left hi,dite_eq_left hj,
    dite_eq_left ha,mul_div_cancel_left₀ _ h]
  simp only [remaining,dite_eq_left x',Even.piece,Tilt.leading,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.sum_div,mul_sub]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.sum_sub_distrib]
  ring

def subtracted (K : Mom) (a e : ℝ) (F : Cutoffs → ℝ → ℂ) (x : ℝ × ℝ) :=
  F (W a x.2) x.1 - (x.1:ℂ)^3 * Tilt.leading p K (W a x.2) e -
    Strip.moment (Strip.allSigns p K e x.2) x.1

include hi hj hk hl al hz hp ha he he' in
theorem fixed (F : Cutoffs → ℝ → ℂ) (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h) :
    finishes (subtracted p K a e F) := by
  have b : finishes (fun x => Join.integral (W a x.2) p K e x.1 -
      remaining (W a x.2) p K hi hj e x.1) := by
    unfold finishes
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ⟨_,Wedge.equal_time p K hi hj hk hl al hz hp ha he he' (h:=h) hh⟩
  have m := (remainder p hi hj hk hl al ha he he').scale (fun h => (h:ℂ)^(9/2:ℂ))
  apply ((b.add m).add (Inner.sixth p ha he he' hi hj hk hl al)).congr
  filter_upwards [start,Wedge.ht.eventually hf] with x hx f
  have h : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [subtracted,f,Strip.moment,mul_div_cancel₀ _ h]
  ring
end MWZ.Inner
