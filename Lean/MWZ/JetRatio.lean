module
public import MWZ.JetSignal
/-! Compare directly to the separate computation with sharp ordering.
On the factorized side the two Abel parameters are sent to zero at
each fixed hierarchy. The ordered calculation uses its own limit order. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Branch (Point joint)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Spectrum MWZ.Span
def rate (K : Mom) (h : ℝ) (t : Point) :=
  (off p (Span.change K h) t -
    Local.printedLocal p (mag (K 1)) (mag (Mean.up h (K 3)))) / (h:ℂ)^(9/2:ℂ)

include H in
lemma hierarchy (hl : 0 < p.l) (ha : p.α ≠ 0) :
    let K := sortedMom (X 0)
    ∀ᶠ h in pos0, Tendsto (rate p K h) joint (𝓝 (-released p K h)) := by
  intro K
  have i := Trace.pos H 1
  have j := Trace.pos H 3
  filter_upwards [Ioo_mem_nhdsGT (div_pos j i)] with h hh
  have u := Mean.pos hh.1 j
  have m : mag (Mean.up h (K 2)) = mag (Mean.up h (K 3)) := by
    rw [Mean.size hh.1,Mean.size hh.1,(Trace.aligned H).1.2]
  have z : Mean.up h (K 2) + Mean.up h (K 3) = 0 := by
    funext n
    change K 2 n / h + K 3 n / h = 0
    rw [← add_div,show K 2 n + K 3 n = 0 from congrFun (Trace.aligned H).2 n,zero_div]
  have g := integral p (Span.change K h) i u (Trace.aligned H).1.1 m (early H) z hl
  have v : mag (K 1) < mag (Mean.up h (K 3)) := by
    rw [Mean.size hh.1,lt_div_iff₀ hh.1,mul_comm]
    exact (lt_div_iff₀ i).mp hh.2
  have s := Local.identify p (K 1) (Mean.up h (K 3)) i u ha
  rw [decide_eq_false v.not_gt] at s
  have r := (g.sub_const (Local.printedLocal p (mag (K 1)) (mag (Mean.up h (K 3))))).div_const
    ((h:ℂ)^(9/2:ℂ))
  have d : (h:ℂ)^(9/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.1.ne'))
  rw [show Local.selected p (Span.change K h 1) (Span.change K h 3) false =
    Local.printedLocal p (mag (K 1)) (mag (Mean.up h (K 3))) from s,
    sub_right_comm,sub_self,zero_sub,exact_scale p K i j hh.1,neg_div,mul_div_cancel_left₀ _ d] at r
  exact r

include H in
theorem agree (hl : 0<p.l) (ha : p.α ≠ 0) :
    let K := sortedMom (X 0)
    Tendsto (fun x : Past.Arg × Point =>
      Past.test p K x.1 - rate p K x.1.2.2 x.2) (Past.Flow.curry joint) (𝓝 0) := by
  intro K
  apply cascade (Past.waveform p H hl)
  filter_upwards [Past.ratio.eventually (hierarchy p H hl ha)] with t ht
  simpa only [sub_neg_eq_add] using ht.const_sub (Past.test p K t)
end MWZ.Surface
