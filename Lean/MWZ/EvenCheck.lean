module
public import MWZ.EvenStrip
/-! Criterion in terms of the physical strip integrals alone. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
variable {K : Mom} (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (hk : 0<mag (K 2))
    (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    (ha : a<0) (he : 0<e) (he' : e≤1)

def strip (K : Mom) (a e b h : ℝ) :=
  if i : 0<mag (K 0) then if j : 0<mag (K 1) then if g : a<0 then
    (h:ℂ)^(9/2:ℂ) * ∑ q, Mean.cycle p q h * stripRow p q i j g (K 2) (K 3) e (h,b)
  else 0 else 0 else 0

lemma at_strip {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) (al : mag (K 0) = mag (K 1)) :
    boundary p hi hj ha e x.2 x.1 = strip p K a e x.2 x.1 := by
  simp only [strip,dite_eq_left hi,dite_eq_left hj,dite_eq_left ha,boundary,
    strip_row p _ hi hj ha al hx]

def stripRead (K : Mom) (a e r : ℝ) (x : ℝ × ℝ) :=
  Join.measured p r (strip p K a e x.2) x.1

include hk hl al hz hp ha he he'
theorem isolate_strip (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1)) (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h) :
    Tendsto (fun t => readAt p a r F t - stripRead p K a e r t)
      joint (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r)) := by
  have m := compare_read p r (boundary p h0 h1 ha e) (strip p K a e) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [start] with x hx
    rw [at_strip p h0 h1 ha hx al,sub_self,zero_div])
  simpa only [stripRead,add_zero,sub_add_sub_cancel] using
    (isolate_jump p h0 h1 hk hl al hz hp ha he he' r F hf).add m

theorem strip_test (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1)) (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)
    (D : Filter (ℝ × ℝ)) (hD : D ≤ Wedge.joint) (z : ℂ) :
    Tendsto (readAt p a r F) D (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r + z)) ↔
    Tendsto (stripRead p K a e r) D (𝓝 z) := by
  have j := (isolate_strip p hk hl al hz hp ha he he' h0 h1 r F hf).mono_left hD
  constructor
  · intro m
    have t := m.sub j
    simpa only [add_sub_cancel_left,sub_sub_cancel] using t
  · intro m
    simpa only [sub_add_cancel] using j.add m

end MWZ.Even
