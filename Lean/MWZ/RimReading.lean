module
public import MWZ.RimProbes
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (diff diff_lim)
variable (hp : 0<p.l) (hs : 0<s) (hh : 0<h) (hu : h≤1) (kr : k<r/h)
  (hx : 0<x) (hx' : x≤1) (z : Bool)

/-- Directly from tilted, finite contours, with the common switch off. -/
def signal (θ : ℝ) (p : Model) (k r s : ℝ) (z : Bool) (h x δ : ℝ) :=
  Pure.result (frame (-1) (h*x)) θ p k (r/h) s (δ/h) z
lemma surface (hh : 0<h) (hx : 0<x) : (frame (-1) (h*x)).b = -(h*x) := by
  rw [frame,dite_eq_left ⟨by norm_num,mul_pos hh hx⟩];rfl
lemma surface_ok (hh : 0<h) (hu : h≤1) (hx : 0<x) (hx' : x≤1) :
    -1≤(frame (-1) (h*x)).b := by
  rw [surface hh hx];exact neg_le_neg ((mul_le_of_le_one_right hh.le hx').trans hu)

include ht hp hk hs hh hu kr hx hx' in
lemma samples_to_signal (n : ℕ) (hd : 0≤d) (ha : 0≤a) :
    Tendsto (fun i => takeSix p z
      (fun t => diff d (data (frame (-1) (h*x)) θ p k r h t 0) n a)
      (Sector.shrink p.m s i)) atTop (𝓝 (diff d (signal θ p k r s z h x) n a)) := by
  let w := frame (-1) (h*x)
  have b := surface_ok hh hu hx hx'
  have lim (δ : ℝ) (j : 0≤δ) :
      Tendsto (fun i => fixedAt w θ p k (r/h) s (δ/h) z i) atTop
        (𝓝 (signal θ p k r s z h x δ)) := by
    have y := div_nonneg j hh.le
    unfold signal
    apply Tendsto.congr' (at_ray w ht p hk (hk.trans kr) hs y z)
    rcases y.eq_or_lt with e|e
    · rw [← e]; exact (Pure.no_switch w b ht p hp hk kr hs z).1
    rw [recovers w b ht p hp hk kr hs e]
    exact Pure.soft w b ht p hp hk kr hs e z
  apply (diff_lim (f:=fun i y => fixedAt w θ p k (r/h) s (y/h) z i) lim n hd ha).congr'
  exact Eventually.of_forall fun i => linear p z n (s:=Sector.shrink p.m s i)
    (fun t => data w θ p k r h t 0)

include ht hp hk hr hs in
theorem remainder (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {h x d : ℝ}, 0<h → h≤1 → k<r/h → 0<x → x≤1 → 0<d → d≤1 →
      ‖diff d (signal θ p k r s z h x) (193*M+2) 0‖ ≤ C*(h⁻¹^33 * d^M) := by
  obtain ⟨C,c,u⟩ := tail ht p hk hr M
  refine ⟨cost p*C,mul_nonneg (cost_nn p) c,?_⟩
  intro h x d hh hu kr hx hx' hd hd'
  rw [mul_assoc]
  apply le_of_tendsto (samples_to_signal ht p hk hp hs hh hu kr hx hx' z _ hd.le le_rfl).norm
  have v : ∀ᶠ t in pos0, ‖diff d (data (frame (-1) (h*x)) θ p k r h t 0)
      (193*M+2) 0‖ ≤ C*(h⁻¹^33 * d^M) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hk hr) (by norm_num : (0:ℝ)<4))] with t j
    exact u (surface hh hx) hh hu hx hx' j.1 j.2.le hd hd'
  exact (Sector.shrinking p.m (Action.mu_pos p.principal) hs).eventually (six p z v)

include ht hp hk hr hs in
theorem control :
    ∃ C : ℝ, 0≤C ∧ ∀ {h x y d a : ℝ}, 0<h → h≤1 → k<r/h → 0<x → x≤1 → 0<y → y≤x →
    0≤a → 0≤d → d≤1 →
    ‖diff d (signal θ p k r s z h x) 2 a - diff d (signal θ p k r s z h y) 2 a‖ ≤ C * rate h x := by
  obtain ⟨C,c,u⟩ := all_cuts ht p hk hr
  refine ⟨cost p*C,mul_nonneg (cost_nn p) c,?_⟩
  intro h x y d a hh hu kr hx hx' hy hy' ha hd hd'
  rw [mul_assoc]
  let f := fun x t => diff d (data (frame (-1) (h*x)) θ p k r h t 0) 2 a
  have v : ∀ᶠ t in pos0, ‖f x t-f y t‖ ≤ C * rate h x := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hk hr) (by norm_num : (0:ℝ)<4))] with t j
    exact u (surface hh hx) (surface hh hy) hh hu hx hx' hy hy' j.1 j.2.le ha hd hd'
  have R := (samples_to_signal ht p hk hp hs hh hu kr hx hx' z 2 hd ha).sub
    (samples_to_signal ht p hk hp hs hh hu kr hy (hy'.trans hx') z 2 hd ha)
  apply le_of_tendsto R.norm
  have U := (Sector.shrinking p.m (Action.mu_pos p.principal) hs).eventually (six p z v)
  simp only [linear_sub]
  exact U

end MWZ.Rim
