module
public import MWZ.EvenTags
/-! Only the attachment sign jump of the direct nonderivative row remains in the joint frequency limit. -/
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

def boundary (ha : a<0) (e b h : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * ∑ q, Mean.cycle p q h * jump p q hi hj ha (K 2) (K 3) e (h,b)

include hk hl al he he' in
theorem principal :
    Tendsto (fun x : ℝ × ℝ =>
      (remaining (W a x.2) p K hi hj e x.1 -
        (x.1:ℂ)^3 * Tilt.leading p K (W a x.2) e - boundary p hi hj ha e x.2 x.1) /
        (x.1:ℂ)^(9/2:ℂ)) joint (𝓝 0) := by
  have d := tendsto_finsetSum Finset.univ fun q _ =>
    (tendsto_finsetSum Finset.univ fun z _ => each p q hi hj hk hl ha al he he' z).add
      (cycled p q hi hj hk hl ha al he he')
  simp only [Finset.sum_const_zero,zero_add] at d
  apply d.congr'
  filter_upwards [start] with x hx
  have x' := hx.1
  have h : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr x'.ne'))
  rw [sub_div _ (boundary _ _ _ _ _ _ _),boundary,mul_div_cancel_left₀ _ h]
  simp only [remaining,dite_eq_left x',piece,Tilt.leading,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.sum_div,mul_sub]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.sum_sub_distrib]
  ring

lemma remove_cubic (r : ℝ) (b : ℂ) (G : ℝ → ℂ) :
    Join.measured p r (fun t => G t - (t:ℂ)^3 * b) h = Join.measured p r G h := by
  have d : Join.diff (fun t => G t - (t:ℂ)^3 * b) = Join.diff G := by
    funext t
    simp only [Join.diff,ofReal_mul,ofReal_ofNat]
    ring
  rw [Join.measured,d,← Join.measured]

include hk hl al he he' in
theorem reduction (r : ℝ) :
    Tendsto (fun x : ℝ × ℝ => readAt p a r (fun w => remaining w p K hi hj e) x -
      Join.measured p r (boundary p hi hj ha e x.2) x.1) joint (𝓝 0) := by
  have v := compare_read p r
    (fun b h => remaining (W a b) p K hi hj e h - (h:ℂ)^3 * Tilt.leading p K (W a b) e)
    (boundary p hi hj ha e) (principal p hi hj hk hl al ha he he')
  simpa only [remove_cubic,readAt] using v

include hk hl al hz hp he he'
theorem isolate_jump (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h) :
    Tendsto (fun t => readAt p a r F t -
      Join.measured p r (boundary p hi hj ha e t.2) t.1)
      joint (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r)) := by
  have k := (Wedge.isolate p hi hj hk hl al hz hp ha he he' r F hf).add
    (reduction p hi hj hk hl al ha he he' r)
  simpa only [add_zero,sub_add_sub_cancel] using k

theorem criterion (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)
    (D : Filter (ℝ × ℝ)) (hD : D ≤ Wedge.joint) (z : ℂ) :
    Tendsto (readAt p a r F) D (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r + z)) ↔
    Tendsto (fun t => Join.measured p r (boundary p hi hj ha e t.2) t.1) D (𝓝 z) := by
  have j := (isolate_jump p hi hj hk hl al hz hp ha he he' r F hf).mono_left hD
  constructor
  · intro m
    have t := m.sub j
    simpa only [add_sub_cancel_left,sub_sub_cancel] using t
  · intro m
    simpa only [sub_add_cancel] using j.add m

end MWZ.Even
