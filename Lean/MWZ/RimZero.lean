module
public import MWZ.RimGap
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
include ht hk hr in
theorem close :
    ∃ C : ℝ, 0≤C ∧ ∀ {w W : Cutoffs} {s h x y d a : ℝ}, w.b = -(h*x) → W.b = -(h*y) →
      0<h → h≤1 → 0<x → x≤1 → x/2≤y → y≤x → 0<s → s≤min k r/4 → 0≤a → 0≤d → d≤1 →
      ‖diff d (data w θ p k r h s 0) 2 a - diff d (data W θ p k r h s 0) 2 a‖ ≤ C * rate h x := by
  obtain ⟨B,b,g⟩ := high ht p hk hr
  obtain ⟨C,c,j⟩ := past ht p hk hr
  let T := B+B+C*16
  have t : 0≤T := by unfold T; positivity
  refine ⟨2^5983*T,mul_nonneg (pow_nonneg (by norm_num) _) t,?_⟩
  intro w W s h x y d a bw bW hh hu hx hx' hy hy' hs hs' ha hd hd'
  have rn : 0≤rate h x := by unfold rate; positivity
  let F := fun e => diff d (data w θ p k r h s e) 2 a - diff d (data W θ p k r h s e) 2 a
  obtain ⟨P,U⟩ := probe_range hx hx'
  rw [mul_assoc ((2:ℝ)^5983)]
  apply recover (f:=F) P.le
  · intro e he
    have v : -x≤w.b := by rw [bw];exact neg_le_neg (mul_le_of_le_one_left hx.le hu)
    have u : -x≤W.b := by
      rw [bW]
      exact neg_le_neg ((mul_le_mul_of_nonneg_left hy' hh.le).trans (mul_le_of_le_one_left hx.le hu))
    apply (j v u hx' hh hu ha hd hd' P U he hs hs').trans
    rw [identity hh hx,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg b b)) rn
  unfold F
  rw [diff_sub]
  have m := g bw hh hu hx hx' (half_le_self hx.le) le_rfl hs hs' ha hd
  have n := g bW hh hu hx hx' hy hy' hs hs' ha hd
  apply ((norm_sub_le _ _).trans (add_le_add m n)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) rn

end MWZ.Rim
