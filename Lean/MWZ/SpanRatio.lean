module
public import MWZ.SpanPull
public import MWZ.SpanPast
/-! Separate the analytic power and estimate both errors relative to
the heavy oscillation, for a shared initial surface. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  (q : Bool) {n : ℕ} {e h : ℝ}

lemma combine (hh : 0<h) (R L B : ℂ) :
    (L-B)/(h:ℂ)^(3/2:ℂ) + Mean.cycle p q h * R =
    (Mean.dilation p h (!q) * ((h:ℂ)^ix (Split.freq p q) * L + (h:ℂ)^(3/2:ℂ)*R)
     - (h:ℂ)^3*B)/(h:ℂ)^(9/2:ℂ) := by
  rw [← Mean.scale9_eq hh,Mean.scale9]
  have t := ofReal_ne_zero.mpr hh.ne'
  have u : (h:ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl t)
  change _ = ((h:ℂ)^3*Mean.cycle p q h * _ - _) / _
  field_simp
  linear_combination -L * Mean.cancel p q hh

theorem ratio (he : 0<e) (eq : mag i = mag j) (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ v, acceptable v G) (hg : ∀ u, Growth w.b (G u))
    (rel : ∀ h : ℝ, 0<h → w.a ≤ h*w.b →
      physical w p hi hj q e F r h = Mean.dilation p h (!q) *
        against (back w h) (damp e G) r (Mean.zoom (back w h) p hi hj q w.ha h)) :
    Tendsto (fun h : ℝ => (physical w p hi hj q e F r h -
       (h:ℂ)^3 * leadingAt w p (mag j) q e G r)/(h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have m : Tendsto (fun h => Mean.cycle p q h * against (back w h) (damp e G) r
       (Mean.normalized w p hi hj q w.ha h)) (𝓝[>] 0) (𝓝 0) := by
    have t := (tests w p hi hj q he eq r hf hg).norm
    rw [norm_zero] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [norm_mul,Mean.unit p q (mem_Ioi.mp hh),one_mul]
  have y := (tails w p (mag j) q he r hf hg).add m
  rw [zero_add] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually
    (Ioo_mem_nhdsLT w.ha)] with h hh u
  have v := Mean.separate (back w h) p hi hj q w.ha eq hh (start_eq w hh).le r
    (reg _ G (hf _) e)
  rw [same] at v
  rw [rel h hh u.1.le,v]
  exact combine p q hh _ _ _
end MWZ.Span
