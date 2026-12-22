module
public import MWZ.RimZero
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

def ratio : ℝ := (1/2:ℝ)^((1:ℝ)/16)
lemma ratio_lt : ratio < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
lemma ratio_nn : 0≤ratio := by unfold ratio; positivity
lemma half_rate (hx : 0<x) : rate h (x/2) = ratio * rate h x := by
  rw [rate,rate,ratio,show x/2=1/2*x by ring,Real.mul_rpow (by norm_num) hx.le]
  ring

def endAt (h x : ℝ) (hh : 0<h) (hx : 0<x) : Cutoffs :=
  ⟨-2,-(h*x),by norm_num,neg_lt_zero.mpr (mul_pos hh hx)⟩

lemma chain {C : ℝ} (c : 0≤C) (hh : 0<h) (f : Cutoffs → ℂ)
    (t : ∀ {w W : Cutoffs} {x y : ℝ}, w.b = -(h*x) → W.b = -(h*y) →
      0<x → x≤1 → x/2≤y → y≤x → ‖f w-f W‖ ≤ C*rate h x)
    {y : ℝ} (bw : w.b = -(h*x)) (bW : W.b = -(h*y)) (hx : 0<x) (hx' : x≤1)
    (hy : 0<y) (hy' : y≤x) : ‖f w-f W‖ ≤ C/(1-ratio)*rate h x := by
  have j := sub_pos.mpr ratio_lt
  have a : C≤C/(1-ratio) := (le_div_iff₀ j).mpr
    (mul_le_of_le_one_right c (sub_le_self _ ratio_nn))
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_const x
  rw [zero_mul] at z
  obtain ⟨n,v⟩ := (z.eventually (gt_mem_nhds hy)).exists
  change (1/2:ℝ)^n*x<y at v
  clear z
  induction n generalizing x w with
  | zero => rw [pow_zero,one_mul] at v; exact (not_lt.mpr hy' v).elim
  | succ n ih =>
    by_cases m : x/2≤y
    · exact (t bw bW hx hx' m hy').trans (mul_le_mul_of_nonneg_right a (by unfold rate;positivity))
    let X := endAt h (x/2) hh (half_pos hx)
    have p : X.b = -(h*(x/2)) := rfl
    have g := t bw p hx hx' le_rfl (half_le_self hx.le)
    have l := ih p (half_pos hx) ((half_le_self hx.le).trans hx') (le_of_not_ge m)
      (by rw [pow_succ,mul_assoc] at v;convert v using 1; ring)
    rw [half_rate hx] at l
    apply ((norm_sub_le_norm_sub_add_norm_sub (f w) (f X) (f W)).trans (add_le_add g l)).trans
    exact le_of_eq (by field_simp;ring)

include ht hk hr in
theorem all_cuts :
    ∃ C : ℝ, 0≤C ∧ ∀ {w W : Cutoffs} {s h x y d a : ℝ}, w.b = -(h*x) → W.b = -(h*y) →
      0<h → h≤1 → 0<x → x≤1 → 0<y → y≤x → 0<s → s≤min k r/4 → 0≤a → 0≤d → d≤1 →
      ‖diff d (data w θ p k r h s 0) 2 a - diff d (data W θ p k r h s 0) 2 a‖ ≤ C * rate h x := by
  obtain ⟨C,c,g⟩ := close ht p hk hr
  refine ⟨C/(1-ratio),div_nonneg c (sub_nonneg.mpr ratio_lt.le),?_⟩
  intro w W s h x y d a bw bW hh hu hx hx' hy hy' hs hs' ha hd hd'
  exact chain c hh (fun w => diff d (data w θ p k r h s 0) 2 a)
    (fun u v j l t i => g u v hh hu j l t i hs hs' ha hd hd') bw bW hx hx' hy hy'

end MWZ.Rim
