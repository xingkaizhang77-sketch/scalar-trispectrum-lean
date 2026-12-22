module
public import MWZ.RimPast
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (Axis Scene volumeBound diff)
def ref : Cutoffs := ⟨-2,-1,by norm_num,by norm_num⟩

lemma scale_mass (hh : 0<h) (hu : h≤1) (hx : 0<x) (hx' : x≤1) (bw : w.b = -(h*x)) :
    volumeBound w ≤ (h*x)⁻¹^12 * volumeBound ref := by
  have j := Moment.scaled_vol ref (mul_pos hh hx) ((mul_le_of_le_one_right hh.le hx').trans hu)
  have b : (Span.phys ref (mul_pos hh hx)).b = w.b := by
    change h*x*(-1) = w.b
    rw [bw,mul_neg_one]
  simpa only [volumeBound,Pure.mass,b] using j

include hk hr in
lemma scene (hh : 0<h) (hu : h≤1) (_hx : 0<x) (hx' : x≤1) (bw : w.b = -(h*x))
    (hs : 0<s) (hs' : s≤min k r/4) :
    Scene (min k r) (max k r) w h (Geometry.quad k (r/h) s) := by
  have u := Moment.scene ref hh hu hk hr hs hs'
  have z : -w.b ≤ -(Span.phys ref hh).b := by
    rw [bw,neg_neg]
    change h*x ≤ -(h*(-1))
    rw [mul_neg_one,neg_neg]
    exact mul_le_of_le_one_right hh.le hx'
  have m : Moment.limitSize ref k r = max k r := by simp [Moment.limitSize,ref]
  rw [m] at u
  exact ⟨u.positive,hh,u.low,u.high,u.left,u.right,
    (mul_le_mul_of_nonneg_left z (u.positive.le.trans u.low)).trans u.leftCap,
    (mul_le_mul_of_nonneg_left z (u.positive.le.trans u.high)).trans u.rightCap,u.large⟩

include ht hk hr in
theorem grid (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {w : Cutoffs} {h x s d : ℝ}, 0<h → h≤1 → 0<x → x≤1 →
      w.b = -(h*x) → 0<s → s≤min k r/4 → 0≤d → ∀ j : Axis,
      ‖diff d (fun u => Sector.sum w θ p (Geometry.quad k (r/h) s) s
        (j.first u) (j.extra h u) collapsed) n 0‖ ≤ C * (h*x)⁻¹^12 * d^n := by
  obtain ⟨C,c,g⟩ := Moment.channel (κ:=min k r) (L:=max k r) ht p n (S:=collapsed) (fun _ i => i)
  have V := Moment.volume_nn ref
  refine ⟨volumeBound ref * 2^n * C,by positivity,?_⟩
  intro w h x s d hh hu hx hx' bw hs hs' hd j
  apply (g j (scene hk hr hh hu hx hx' bw hs hs') hs hs' hd).trans
  apply (mul_le_mul_of_nonneg_right (scale_mass hh hu hx hx' bw) (by positivity : 0≤(2*d)^n*C)).trans
  exact le_of_eq (by rw [mul_pow]; ring)

end MWZ.Rim
