module
public import MWZ.WedgeTest
/-! Necessary and sufficient test at each frequency, on any path to both endpoints, for the complete measured integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {K : Mom} (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (hk : 0<mag (K 2))
    (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    {a : ℝ} (ha : a<0) (he : 0<e) (he' : e≤1)

def readAt (a r : ℝ) (F : Cutoffs → ℝ → ℂ) (t : ℝ × ℝ) :=
  Join.measured p r (F (W a t.2)) t.1

include hi hj hk hl al hz hp ha he he'
theorem isolate (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h) :
    Tendsto (fun t => readAt p a r F t -
      readAt p a r (fun w => remaining w p K hi hj e) t)
      joint (𝓝 (group p (coeff p K e (frozen p K a)) r)) := by
  let A := coeff p K e (frozen p K a)
  let R := closed p K a e
  let G := fun h => R h (frozen p K a)
  let U := fun b h => F (W a b) h - remaining (W a b) p K hi hj e h
  have s : Tendsto (fun t : ℝ × ℝ => (U t.2 t.1 - G t.1) / (t.1:ℂ)^(9/2:ℂ))
      joint (𝓝 0) := by
    have m := (full_window p K hi hj hk hl al hz hp ha he he').sub
      ((closed_limit p hk hl he he' ha (frozen p K a)).comp ht)
    rw [sub_zero] at m
    apply m.congr'
    filter_upwards [ht.eventually hf] with x hx
    simp only [Function.comp_apply,U,hx,sub_sub_sub_cancel_right,sub_div,G,R]
  have k : Tendsto (fun h : ℝ => (G h - (h:ℂ)^3*0) / (h:ℂ)^(9/2:ℂ) - synthesis p A h)
      pos0 (𝓝 0) := by
    simp only [mul_zero,sub_zero]
    exact closed_limit p hk hl he he' ha _
  have b := (compare_read p r U (fun _ => G) s).add ((extract p A r G 0 k).comp ht)
  rw [zero_add] at b
  apply b.congr
  intro x
  simp only [Function.comp_apply,sub_add_cancel,U,linear,readAt]

theorem criterion (r : ℝ) (F : Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)
    (D : Filter (ℝ × ℝ)) (hD : D ≤ joint) (z : ℂ) :
    Tendsto (readAt p a r F) D (𝓝 (group p (coeff p K e (frozen p K a)) r + z)) ↔
    Tendsto (readAt p a r (fun w => remaining w p K hi hj e)) D (𝓝 z) := by
  have j := (isolate p hi hj hk hl al hz hp ha he he' r F hf).mono_left hD
  constructor
  · intro m
    have t := m.sub j
    simpa only [add_sub_cancel_left,sub_sub_cancel] using t
  · intro m
    simpa only [sub_add_cancel] using j.add m

end MWZ.Wedge
