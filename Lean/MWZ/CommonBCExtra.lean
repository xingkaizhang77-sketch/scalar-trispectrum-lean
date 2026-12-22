module
public import MWZ.CommonBCExtraLimit
/-! The extra charged response forced by common observation time.
Both incoming primitives have decaying tilted lifts. On the real late
interval every auxiliary source density is absolutely integrable. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.BDOrderBC
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.LogPlane
lemma gap_transport (p : Model) (hk : 0<k) (ht : 0<t) (hi : 0<mag i)
    (a d : Bool) (hx : x<0) :
    let U := leftMode p a k
    let M := extra p t i d
    span U (M a) (M (!a)) x = span U (M a) (M (!a)) (-1) -
      (∫ y in (-1:ℝ)..x, density U (M a) y) +
      (∫ y in (-1:ℝ)..x, density U (M (!a)) y) := by
  intro U M
  let H := gapWave U (M a) (M (!a))
  have u : IntervalIntegrable H volume x 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (nice_gap p hk ht hi a d hx)
  have e : H = fun y => density U (M a) y - density U (M (!a)) y := by
    funext y
    simp only [H,gapWave,density,mul_sub,sub_div]
  have h (b : Bool) : IntervalIntegrable (density U (M b)) volume (-1) x := by
    obtain ⟨_,_,h,_⟩ := nice_left p hk ht hi a d b
    exact (h.mono (negInterval neg_one_lt_zero hx)).intervalIntegrable
  have j : IntervalIntegrable H volume (-1) x := by rw [e]; exact (h a).sub (h (!a))
  have y := intervalIntegral.integral_add_adjacent_intervals j u
  rw [intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_of_le neg_one_lt_zero.le] at y
  have z : (∫ y in (-1:ℝ)..x, H y) =
      (∫ y in (-1:ℝ)..x, density U (M a) y) -
      (∫ y in (-1:ℝ)..x, density U (M (!a)) y) := by
    rw [e,intervalIntegral.integral_sub (h a) (h (!a))]
  unfold span
  rw [← y,z]
  ring

theorem extraAdmits (_hp : Physical p P) (_ha : p.α ≠ 0) (hk : 0<k)
    (ht : 0<t) (hi : 0<mag i) (_hk' : k<t+mag i) (a d : Bool) :
    Admits a (max 0 (k+-t)) (hard p k a (extra p t i d)) := by
  let M := extra p t i d
  choose S l using branchExtra p ht hi d
  refine ⟨_,graded hk l p a (neg_lt_zero.mpr ht) (span (leftMode p a k) (M a) (M (!a)) (-1)),?_⟩
  intro x hx
  have dm := (large_mode p a hk).density (l a)
  have dp := (other_mode p a hk).density (l (!a))
  have r := (nice_tail (nice_right p hk ht hi a d a)
    ((small_mode p a hk).density (l a)) (by linarith) hx).2
  have s := (nice_tail (nice_left p hk ht hi a d (!a)) dp (by linarith) hx).2
  have g := (nice_release p hk ht hi a d).2 x hx
  rw [r,s,gap_transport p hk ht hi a d hx] at g
  rw [dm.ftc neg_one_lt_zero hx,dp.ftc neg_one_lt_zero hx,basepoint,
    LogPlane.zero (f:=vol (weight (large p a k) (S a))) dm.grade.time.diff,
    LogPlane.zero (f:=vol (weight (large p a k) (S (!a)))) dp.grade.time.diff] at g
  rw [BDOrderBC.green,large_real p a hk hx,(small_mode p a hk).real _ hx,g]
  unfold incoming outgoing BDOrderBC.tail M
  ring

theorem extraGap (_hp : Physical p P) (_ha : p.α ≠ 0) (hk : 0<k)
    (ht : 0<t) (hi : 0<mag i) (_hk' : k<t+mag i) (a d : Bool) (hx : x<0) :
    ExtraGap p k t i a d x := nice_gap p hk ht hi a d hx

theorem extraInside (_hp : Physical p P) (_ha : p.α ≠ 0) (hk : 0<k)
    (ht : 0<t) (hi : 0<mag i) (_hk' : k<t+mag i) (a d : Bool) :
    ExtraInside p k t i a d := (nice_release p hk ht hi a d).1

lemma nice_bound {U H : Wave} {F : Hol} {r : ℝ} (h : Nice (density U H))
    (f : Lift a r (density U H) F) (hr : r<0) :
    ∃ C : ℝ, ∀ x ∈ Ioo (-1:ℝ) 0, ‖primi U H x‖ ≤ C := by
  refine ⟨‖primi U H (-1)‖ + (∫ y in Ioc (-1:ℝ) 0, ‖density U H y‖),?_⟩
  intro x hx
  have v : primi U H x = primi U H (-1) + ∫ y in (-1:ℝ)..x, density U H y := by
    rw [(nice_tail h f hr hx.2).2,(nice_tail h f hr neg_one_lt_zero).2,
      f.ftc neg_one_lt_zero hx.2,BDOrderBC.tail,BDOrderBC.tail]
    ring
  rw [v,intervalIntegral.integral_of_le hx.1.le]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set (h.late neg_one_lt_zero).norm
    (.of_forall fun _ => norm_nonneg _) (.of_forall (fun _ h => ⟨h.1,h.2.trans hx.2.le⟩)))

theorem extraBound (_hp : Physical p P) (_ha : p.α ≠ 0) (hk : 0<k)
    (ht : 0<t) (hi : 0<mag i) (_hk' : k<t+mag i) (a d : Bool) :
    ∃ C : ℝ, ∀ x ∈ Ioo (-1:ℝ) 0, ‖hard p k a (extra p t i d) x‖ ≤ C := by
  let M := extra p t i d
  let H := gapWave (leftMode p a k) (M a) (M (!a))
  choose S l using branchExtra p ht hi d
  obtain ⟨G,hG,b⟩ := field_bound p
  obtain ⟨C,r⟩ := nice_bound (nice_right p hk ht hi a d a)
    ((small_mode p a hk).density (l a)) (by linarith)
  obtain ⟨D,s⟩ := nice_bound (nice_left p hk ht hi a d (!a))
    ((other_mode p a hk).density (l (!a))) (by linarith)
  refine ⟨G*C + G*((∫ y in Ioc (-1:ℝ) 0, ‖H y‖) + D),?_⟩
  intro x hx
  rw [(nice_release p hk ht hi a d).2 x hx.2]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have u : G*(-x)^(3/2:ℝ) ≤ G := mul_le_of_le_one_right hG
    (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num))
  have w : IntegrableOn H (Ioc (-1:ℝ) 0) := nice_gap p hk ht hi a d neg_one_lt_zero
  apply add_le_add (mul_le_mul ((b a _ hk x hx.2).1.trans u) (r x hx) (norm_nonneg _) hG)
  apply mul_le_mul ((b a _ hk x hx.2).2.trans u) _ (norm_nonneg _) hG
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (s x hx)
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set w.norm
    (.of_forall fun _ => norm_nonneg _) (.of_forall (fun _ h => ⟨hx.1.trans h.1,h.2⟩)))
end MWZ.CommonBC
