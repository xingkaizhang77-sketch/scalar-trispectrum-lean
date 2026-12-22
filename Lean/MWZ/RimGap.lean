module
public import MWZ.RimGrid
public import MWZ.RimShift
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (diff diff_sub)
lemma identity (hh : 0<h) (hx : 0<x) : loss (probe x) h x = 16 * rate h x := by
  have z : (probe x)^31 = x^((1:ℝ)/16) := by
    rw [probe,← Real.rpow_mul_natCast hx.le]; norm_num
  have t : x^((1:ℝ)/8) = (x^((1:ℝ)/16))^2 := by
    rw [← Real.rpow_mul_natCast hx.le];norm_num
  rw [loss,rate,z,t]
  field_simp

lemma mixed {n : ℕ} {F : ℝ → ℝ → ℂ} {A : ℝ} (h : ∀ y, 0≤y → ‖diff l (fun e => F e y) n 0‖ ≤ A)
    (ha : 0≤a) (hd : 0≤d) :
    ‖diff l (fun e => diff d (F e) 2 a) n 0‖ ≤ 4*A := by
  simp only [Moment.diff, diff_sub]
  apply (norm_sub_le _ _).trans
  rw [show 4*A=(A+A)+(A+A) by ring]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add (h _ ha) (h _ (add_nonneg ha hd))))
    ((norm_sub_le _ _).trans (add_le_add (h _ (add_nonneg ha hd)) (h _ (by positivity))))

lemma probe_range (hx : 0<x) (hu : x≤1) : 0<probe x ∧ probe x≤1 :=
  ⟨Real.rpow_pos_of_pos hx _,Real.rpow_le_one hx.le hu (by norm_num)⟩

include ht hk hr in
lemma high :
    ∃ B : ℝ, 0≤B ∧ ∀ {w : Cutoffs} {s h x y d a : ℝ}, w.b= -(h*y) →
      0<h → h≤1 → 0<x → x≤1 → x/2≤y → y≤x → 0<s → s≤min k r/4 → 0≤a → 0≤d →
      ‖diff (probe x) (fun e => diff d (data w θ p k r h s e) 2 a) 5983 0‖ ≤ B * rate h x := by
  obtain ⟨C,c,g⟩ := grid ht p hk hr 5983
  refine ⟨4*(C*2^12),by positivity,?_⟩
  intro w s h x y d a bw hh hu hx hx' hy hy' hs hs' ha hd
  rw [mul_assoc,mul_assoc]
  apply mixed (F:=data w θ p k r h s) _ ha hd
  intro b hb
  apply (g hh hu ((half_pos hx).trans_le hy) (hy'.trans hx') bw hs hs'
    (probe_range hx hx').1.le (.common (b/h) (div_nonneg hb hh.le))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (growth hh hu hx hy) c

end MWZ.Rim
