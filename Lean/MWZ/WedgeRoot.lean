module
public import MWZ.WedgeOrdered
/-! At a common endpoint the homogeneous component moved by the two prescriptions is unique. The remaining time-ordered kernel is isolated without replacing it by zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hi : 0<mag (K 0)) (hj : 0<mag (K 1))
    (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1))
    (hz : K 0+K 1=0) (hp : 0<p.l)
def source : Input := fun b c v => finite p K b c v - flux p K hj v.a b c

include al hz hp in
lemma continuous {a : ℝ} (ha : a<0) : regular (source p K hj) a (frozen p K a) := by
  intro b c
  have s := (finite_end p K hj ha al hz hp b c).sub_const (flux p K hj a b c)
  simp only [Pi.add_apply,add_sub_cancel_right] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [source,window_eq ha (mem_Iio.mp ht)]
  rfl

lemma insert (hh : 0<h) :
    pair w p K e h (source p K hj) =
    pair w p K e h (finite p K) - contact w p K hj e h := by
  simp only [source,pair,contact,dite_eq_left hh,sub_mul,Finset.sum_sub_distrib]
  rfl

include al hk hl
theorem raw_eq (hh : 0<h) :
    Join.integral w p K e h - remaining w p K hi hj e h = pair w p K e h (source p K hj) := by
  rw [insert w p K hj hh,decompose w p K hi hj hk hl al hh,add_sub_cancel_right]

include hz hp
variable {a : ℝ} (ha : a<0) (he : 0<e) (he' : e≤1)
include ha he he'

theorem equal_time (hh : 0<h) :
    Tendsto (fun b => Join.integral (W a b) p K e h -
      remaining (W a b) p K hi hj e h) future (𝓝 (closed p K a e h (frozen p K a))) := by
  simp only [raw_eq _ _ _ hi hj hk hl al hh]
  exact first p hk hl he he' ha (continuous p K hj al hz hp ha) hh

theorem full_window :
    Tendsto (fun t : ℝ × ℝ =>
      (Join.integral (W a t.2) p K e t.1 - remaining (W a t.2) p K hi hj e t.1) /
        (t.1:ℂ)^(9/2:ℂ) - synthesis p (coeff p K e (frozen p K a)) t.1) joint (𝓝 0) := by
  apply (simultaneous p hk hl he he' ha (continuous p K hj al hz hp ha)).congr'
  filter_upwards [start] with t ht
  rw [raw_eq _ _ _ hi hj hk hl al ht.1]

theorem gap :
    Tendsto (fun t : ℝ × ℝ =>
      (Common.timeIntegral (W a t.2) p K e t.1 - remaining (W a t.2) p K hi hj e t.1) /
        (t.1:ℂ)^(9/2:ℂ)) joint (𝓝 0) := by
  have m := (full_window p K hi hj hk hl al hz hp ha he he').sub
    (simultaneous p hk hl he he' ha (base_end p K hj ha al hz hp))
  rw [sub_zero] at m
  apply m.congr'
  filter_upwards [start] with t ht
  rw [← factor_eq _ _ _ hk hl ht.1,factored,sub_sub_sub_cancel_right,← sub_div]
  congr 1
  abel

end MWZ.Wedge
