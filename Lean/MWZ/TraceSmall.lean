module
public import MWZ.TraceLine
/-! Absolute convergence of the inner time integral with the other
endpoint also moving. The early end of the SK contour is fixed. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Late

def two := future ×ˢ future
lemma left : Tendsto Prod.fst two future := tendsto_fst
lemma right : Tendsto Prod.snd two future := tendsto_snd

lemma free (v : ℝ) :
    Free ((0:ℝ):ℂ) (Δ v) (Bulk.power (Δ v)) (fun x => Δ v * Bulk.power (Δ v) x / x) := by
  refine ⟨power_deriv _,fun x hx => ?_⟩
  have hx' := ofReal_ne_zero.mpr hx.ne
  apply (((power_deriv _ x hx).const_mul (Δ v)).div (dreal x) hx').congr_deriv
  simp only [potential,ofReal_zero]
  field_simp
  ring

lemma small {F : Wave} (hi : IntervalIntegrable F volume (-1) 0) :
    Tendsto (fun z : ℝ × ℝ => ∫ t in z.1..z.2, F t) two (𝓝 0) := by
  have ht := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := -1)
    (b₂ := 0) (a := -1) (f := F) (μ := volume)
    (measure_singleton 0) (by norm_num;exact hi)).tendsto
  have h := ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)))
  have g := (h.comp right).sub (h.comp left)
  rw [sub_self] at g
  apply g.congr'
  have w := Icc_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)
  filter_upwards [left.eventually w,right.eventually w] with z x y
  have i : IntervalIntegrable F volume (-1) z.1 :=
    hi.mono_set (by simpa [uIcc_of_le x.1,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
      using Icc_subset_Icc (le_refl (-1:ℝ)) x.2)
  have j : IntervalIntegrable F volume z.1 z.2 :=
    hi.mono_set (by rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)];exact uIcc_subset_Icc x y)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals i j).symm

variable {v : ℝ}
lemma atom (hv : v ≠ 0) (U : Q 0) (l : ℝ) (V : W) {a : ℝ} (ha : a < 0) :
    IntervalIntegrable (fun t => density (Bulk.power (Δ v))
      (fun x => U.f x * (Bulk.power (ix l) x * V.f x)) t) volume a 0 := by
  have h : quad U.f := by simpa using U.jet
  exact SoftRetarded.density_int (free v) hv (U.reg.mul ((oscGood l).1.mul V.reg))
    (h.times (bmul (oscGood l).2 V.bd)) ha

def form (v : ℝ) (U : Q 0) (l : ℝ) (P : Packet) (b : Bool) (d : ℝ) :=
  density (Bulk.power (Δ v)) (fun x => U.f x * (Bulk.power (ix l) x * P.atSK b d x))

lemma closed (U : Q 0) (l : ℝ) (P : Packet) (b : Bool) (d : ℝ) {x : ℝ}
    (hx : x < 0) (hd : d < 0) :
    IntervalIntegrable (form v U l P b d) volume x d :=
  ((density_cont (free v) (U.reg.mul ((oscGood l).1.mul (P.rat b d)))).mono
    (negInterval hx hd)).intervalIntegrable

theorem vanish (hv : v ≠ 0) (U : Q 0) (l : ℝ) (P : Packet) (b : Bool) :
    Tendsto (fun z : ℝ × ℝ => ∫ t in z.1..z.2, form v U l P b z.2 t) two (𝓝 0) := by
  induction P with
  | atom B F G =>
    have h := small (atom hv U l (if b then F else G) (by norm_num : (-1:ℝ) < 0))
    have hb : (fun x : ℝ × ℝ => B.f x.2) =O[two] (fun _ => (1:ℂ)) := by
      apply IsBigO.of_bound (Classical.choose B.bd.exists_pos)
      filter_upwards [right.eventually (Classical.choose_spec B.bd.exists_pos).2.bound] with x hx
      simpa using hx
    have r := hb.mul (isBigO_refl (fun z : ℝ × ℝ => ∫ t in z.1..z.2, density (Bulk.power (Δ v))
      (fun x => U.f x * (Bulk.power (ix l) x * (if b then F else G).f x)) t) two)
    simp only [one_mul] at r
    have m := r.trans_tendsto h
    apply m.congr
    intro z
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [form,density,Packet.atSK]
    ring
  | join P Q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [left.eventually self_mem_nhdsWithin,right.eventually self_mem_nhdsWithin]
      with z x y
    rw [← intervalIntegral.integral_add (closed (v := v) U l P b z.2 x y) (closed (v := v) U l Q b z.2 x y)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [form,density,Packet.atSK]
    ring
end MWZ.Trace
