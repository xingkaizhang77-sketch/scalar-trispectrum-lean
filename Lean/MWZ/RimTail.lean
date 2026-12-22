module
public import MWZ.RimChain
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

/-- Propagate a uniform two-window bound to every higher difference. -/
lemma raise_order {A : ℝ} {f g : ℝ → ℂ} (n : ℕ) (hd : 0≤d)
    (H : ∀ a, 0≤a → ‖diff d f 2 a - diff d g 2 a‖ ≤ A)
    (ha : 0≤a) :
    ‖diff d f (n+2) a - diff d g (n+2) a‖ ≤ 2^n*A := by
  induction n generalizing a with
  | zero => simpa using H a ha
  | succ n ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc,two_mul]
    change ‖(diff d f (n+2) a - diff d f (n+2) (a+d)) -
      (diff d g (n+2) a - diff d g (n+2) (a+d))‖ ≤ _
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (ih ha) (ih (add_nonneg ha hd)))

lemma select (hh : 0<h) (hu : h≤1) (hx : 0<x) (hd : 0<d) (hd' : d≤1)
    (M : ℕ) (hy : d^(16*M)≤x) :
    (h*x)⁻¹^12*d^(193*M+2) ≤ h⁻¹^33*d^M := by
  have m := (one_le_inv₀ hh).mpr hu
  have i := pow_le_one₀ hd.le hd' (n:=2)
  rw [mul_inv,mul_pow,show 193*M+2 = 16*M*12+(M+2) by omega,
    pow_add, pow_mul d (16*M),pow_add,mul_assoc]
  have g : (x⁻¹)^12*(d^(16*M))^12≤1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [inv_mul_le_iff₀ hx,mul_one];exact hy
  rw [← mul_assoc (x⁻¹^12)]
  have l : h⁻¹^12 ≤ h⁻¹^33 := pow_le_pow_right₀ m (by decide)
  exact mul_le_mul l ((mul_le_of_le_one_left (by positivity) g).trans
    (mul_le_of_le_one_right (by positivity) i)) (by positivity) (by positivity)

lemma tuned (hd : 0<d) (M : ℕ) : rate h (d^(16*M)) = h⁻¹^33*d^M := by
  rw [rate,← Real.rpow_natCast_mul hd.le,← Real.rpow_natCast d M]
  congr 2;push_cast;ring

include ht hk hr in
/-- At zero common switch, differences in the right-hand rate
lose no inverse power of the late cutoff, even before the soft limit. -/
theorem tail (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {w : Cutoffs} {s h x d : ℝ}, w.b = -(h*x) →
      0<h → h≤1 → 0<x → x≤1 → 0<s → s≤min k r/4 → 0<d → d≤1 →
      ‖diff d (data w θ p k r h s 0) (193*M+2) 0‖ ≤ C * (h⁻¹^33 * d^M) := by
  obtain ⟨C,c,v⟩ := grid ht p hk hr (193*M+2)
  obtain ⟨B,b,j⟩ := all_cuts ht p hk hr
  refine ⟨C+2^(193*M)*B,by positivity,?_⟩
  intro w s h x d bw hh hu hx hx' hs hs' hd hd'
  let y := d^(16*M)
  have hy : 0<y := by unfold y;positivity
  have hy' : y≤1 := pow_le_one₀ hd.le hd'
  have E {W : Cutoffs} {z : ℝ} (bW : W.b = -(h*z)) (u : 0<z) (u' : z≤1) (l : y≤z) :
      ‖diff d (data W θ p k r h s 0) (193*M+2) 0‖ ≤ C * (h⁻¹^33 * d^M) := by
    apply (v hh hu u u' bW hs hs' hd.le .right).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (select hh hu u hd hd' M l) c
  rw [add_mul]
  rcases le_total y x with z|z
  · exact (E bw hx hx' z).trans (le_add_of_nonneg_right (by positivity))
  let W := endAt h y hh hy
  have bW : W.b = -(h*y) := rfl
  have o := raise_order (193*M) hd.le (fun _ ha =>
    j bW bw hh hu hy hy' hx z hs hs' ha hd.le hd') (le_refl 0)
  rw [show rate h y = _ from tuned (h:=h) hd M,norm_sub_rev,← mul_assoc] at o
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add o (E bW hy hy' le_rfl)).trans_eq (add_comm _ _))

end MWZ.Rim
