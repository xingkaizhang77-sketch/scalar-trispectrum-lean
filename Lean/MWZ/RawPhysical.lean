module
public import MWZ.RawWave
public import MWZ.PhaseExamples
/-! Recover the full physical soft family at a finite window, with
independent soft momentum and switch. Realize every ordered ratio
on momenta satisfying all hard and crossed-channel conditions. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Window.Late MWZ.Spectrum
open MWZ.Span (phys)
include H in
theorem recombine (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (w : Cutoffs) (K : Mom) {h : ℝ} (hh : 0<h)
    (m : sortedMom (X 0) = Span.change K h) :
    let V := phys w hh
    let B := X 0
    (∀ s : ℝ, 0<s → leadingOrders collapsed V p s B =
        kept p s B V V + timeIntegral w p K 0 h) ∧
    Tendsto (fun x : ℝ × ℝ => Link.dyson4 V p p.BG (Y x.1) - kept p x.1 B V V -
      timeIntegral w p K x.2 h - Link.complementary V p B) (pos0 ×ˢ pos0) (𝓝 0) := by
  intro V B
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
  have r (e : ℝ) := raw_input (e := e) w p K (t 0 (by decide)) (t 1 (by decide))
    (j 2 (by decide) le_rfl) (j 3 (by decide) (by decide)) k hh
  simp only [r]
  constructor
  · intro s hs
    rw [equality p H w K hh m]
    exact trees p V B hs H.lower H.refband (by rw [H.zero.1,H.zero.2,add_zero])
  · have i := (action p H g pot hg V).comp
      (show Tendsto Prod.fst (pos0 ×ˢ pos0) pos0 from tendsto_fst)
    have j := (undamp p H w K hh m).comp
      (show Tendsto Prod.snd (pos0 ×ˢ pos0) pos0 from tendsto_snd)
    have t := (i.sub j).sub_const (Link.complementary V p B)
    dsimp only [V,B] at t
    rw [add_sub_cancel_left,sub_self] at t
    exact t

open MWZ.Probe.Geometry
lemma sorted_quad {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r) :
    sortedMom (Geometry.quad k r 0) = Geometry.quad k r 0 := by
  obtain ⟨a,b,c,d⟩ := lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  simp [sortedMom,flipAt,Geometry.quad,Link.mom,a,b,c,d,not_lt.mpr (add_le_add kr kr)]

lemma physical {k r : ℝ} (hk : 0<k) (hr : 0<r) {h : ℝ} (hh : 0<h) (kr : k≤r/h) :
    ∃ Y, Family Y (Geometry.quad k (r/h)) (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
      sortedMom (Geometry.quad k (r/h) 0) = Span.change (Geometry.quad k r 0) h := by
  have u := div_pos hr hh
  obtain ⟨Y,t⟩ := realizable hk u
  refine ⟨Y,t,?_⟩
  rw [sorted_quad hk u kr]
  funext n i
  rcases n with _|_|_|n <;> fin_cases i <;>
    simp [Span.change,Mean.up,Geometry.quad,Link.mom,Geometry.right,transverse,Real.sqrt_sq hr.le,
      Real.sqrt_sq u.le,neg_div]
end MWZ.Common
