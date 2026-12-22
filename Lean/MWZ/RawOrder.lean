module
public import MWZ.RawZero
/-! Reconnect the damped remainder to the original finite window,
including an exact tie and both choices of earlier pair. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Span MWZ.Spectrum

lemma difference (w : Cutoffs) (i j k l : Vec) (q : Bool) :
    products p.m (diff p i j q w) (Local.fp p k l (!q) w) false =
      products p.m (Local.edge p i j q w) (rawAt w p k l (!q)) false -
      products p.m (ctOnly p j q w) (rawAt w p k l (!q)) false := by
  rw [Local.fp,Local.sum_right _ _ _ _ (Local.edge_sum p _ _ _ _)]
  exact Surface.subtract _ _ _ _

theorem by_cases (w : Cutoffs) (K : Mom) :
    delta w p (sortedMom K) = earlier p K w w - direct p K w w := by
  rw [sortedMom,earlier,direct,← Finset.sum_sub_distrib]
  unfold delta
  simp only [difference]
  cases flipAt K
  · simp
  · simp only [ite_true,reverse_product,Fintype.sum_bool,Bool.not_false,Bool.not_true]
    rw [add_comm]
    rfl

include H in
theorem ordered (w : Cutoffs) :
    orderedRest w p (sortedMom (X 0)) + delta w p (sortedMom (X 0)) =
      remainder p w (X 0) := by
  rw [by_cases,← Order.all w p H.lower H.refband (by rw [H.zero.1,H.zero.2,add_zero]) H.pairs]
  unfold ordering remainder
  abel

include H in
theorem equality (w : Cutoffs) (K : Mom) {h : ℝ} (hh : 0<h)
    (m : sortedMom (X 0) = Span.change K h) :
    rest w p K 0 h = remainder p (phys w hh) (X 0) := by
  have a : 0<mag (K 2) := by
    have s := Trace.pos H 2
    rw [m] at s
    change 0<mag (Mean.up h (K 2)) at s
    rw [Mean.size hh,lt_div_iff₀ hh,zero_mul] at s
    exact s
  have b : 0<mag (K 3) := by
    have s := Trace.pos H 3
    rw [m] at s
    change 0<mag (Mean.up h (K 3)) at s
    rw [Mean.size hh,lt_div_iff₀ hh,zero_mul] at s
    exact s
  rw [rest,Tilt.off_sum p K w hh,Spectrum.original p K w hh,
    to_product w p K a b hh,← m,ordered p H]

include H in
theorem undamp (w : Cutoffs) (K : Mom) {h : ℝ} (hh : 0<h)
    (m : sortedMom (X 0) = Span.change K h) :
    Tendsto (fun e => rest w p K e h) pos0 (𝓝 (remainder p (phys w hh) (X 0))) := by
  rw [← equality p H w K hh m,rest]
  have j (n : ℕ) (hn : n < 4) (hk : 2 ≤ n) : 0<mag (K n) := by
    have v := Trace.pos H n hn
    rw [m,Span.change,ite_eq_right (not_lt.mpr hk),Mean.size hh,lt_div_iff₀ hh,zero_mul] at v
    exact v
  have t (n : ℕ) (hn : n < 2) : 0<mag (K n) := by
    have x := Trace.pos H n (by omega)
    rw [m,Span.change,ite_eq_left hn] at x
    exact x
  have k := (Trace.aligned H).1.1
  rw [m] at k
  have b := j 2 (by decide) le_rfl
  have c := j 3 (by decide) (by decide)
  apply Tendsto.add
  · exact tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun z _ =>
      Tilt.fixed_arm w p (t 0 (by decide)) (t 1 (by decide)) q b c hh k z
  · rw [to_product w p K b c hh]
    exact switch_off w p K b c hh
end MWZ.Common
