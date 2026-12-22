module
public import MWZ.OrigRead
import all Clock.CommonLate

/-! The upper endpoint of the cubic IBP. The two SK solutions meet
at the same moving endpoint. Their value is bounded on the window
used by the hard-pair reading. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge
open CommonLate
variable {r m : ℝ}

lemma soft_falls (m : ℝ) : Falls 3 (power (Δ m)) := by
  have g := halfPower.mul (phase m)
  refine ⟨fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt,?_⟩
  apply g.est.congr' _ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp hx)).ne')).symm

def upperSurface (V : Vacuum r m) {F G : Wave} (hf : Source F) (hg : Source G) (b : Cutoffs) :=
  let w := b.window 0 m
  let R := w.solve (Bulk.forward w V.kernel G) F hf.reg
  let S := w.solve (Bulk.backward w V.kernel F) G hg.reg
  surface (external r (-1) (by norm_num)) (combined (Δ m) R.f R.v) b.b -
    surface (external r 1 (by norm_num)) (combined (Δ m) S.f S.v) b.b

theorem upper_zero (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) {ι : Type} {f : Filter ι}
    (b : ι → Cutoffs) (hb : Tendsto (fun i => (b i).b) f future)
    (h : ∀ᶠ i in f, (b i).a ≤ (b i).b ∧ (-(b i).a)*(-(b i).b) ≤ 1) :
    Tendsto (fun i => upperSurface V hf hg (b i)) f (𝓝 0) := by
  have hu := (free_control V.free hm (-1)).1
  have hv := (free_control V.negative hm (-1)).1
  have u := turns hu hv hf.late (InIn.density_cont V.negative hf.reg) (early V.negative V.negData hf)
  have v := turns hv hu hg.late (InIn.density_cont V.free hg.reg) (early V.free V.posData hg)
  obtain ⟨A,_,bd⟩ := u.sub v
  let S : Mode := ⟨power (Δ m),0⟩
  let P := external r (-1) (by norm_num)
  let Q := external r 1 (by norm_num)
  have p : Tendsto (surface P S) future (𝓝 0) :=
    late_surface _ _ _ (H := S) (soft_falls m)
  have q : Tendsto (surface Q S) future (𝓝 0) :=
    late_surface _ _ _ (H := S) (soft_falls m)
  have d := (((p.comp hb).sub (q.comp hb)).norm.mul_const A)
  rw [sub_zero,norm_zero,zero_mul] at d
  apply squeeze_zero_norm' _ d
  filter_upwards [h,hb.eventually (mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)))] with i hi hl
  have a := glue ((b i).window 0 m) V.kernel F G hf.reg hg.reg
  have e : upperSurface V hf hg (b i) =
      (surface P S (b i).b - surface Q S (b i).b) *
         junction V.kernel F G (b i).a V.kernel.u V.kernel.v (b i).b := by
    dsimp only [upperSurface,surface,combined,Pi.mul_apply,P,Q,S]
    dsimp only [Cutoffs.window] at a
    dsimp only [Cutoffs.window]
    rw [a.2.1,a.1]
    ring
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_left (bd _ _ hi.1 (le_of_lt hl) (b i).hb hi.2) (norm_nonneg _)

def clockPower (m : ℝ) : Mode := ⟨power (Δ m),0⟩
def shapeAt (r m x : ℝ) :=
  surface (external r (-1) (by norm_num)) (clockPower m) x -
  surface (external r 1 (by norm_num)) (clockPower m) x

theorem upper_eq (V : Vacuum r m) {F G : Wave} (hf : Source F) (hg : Source G) (b : Cutoffs) :
    upperSurface V hf hg b =
      junction V.kernel F G b.a V.kernel.u V.kernel.v b.b * shapeAt r m b.b := by
  have a := glue (b.window 0 m) V.kernel F G hf.reg hg.reg
  dsimp only [upperSurface,surface,combined,Pi.mul_apply,shapeAt,clockPower,Cutoffs.window]
  dsimp only [Cutoffs.window] at a
  rw [a.2.1,a.1]
  ring

open Clock.InIn in
private lemma regular_top (V : Vacuum r m) {F G : Wave}
    (hf : Source F) (hg : Source G) : Regular (upperSurface V hf hg) := by
  intro e a _ ha hs
  have z : ContinuousOn (sampleAt (upperSurface V hf hg) a) (uIcc a a⁻¹) := by
    let b := -a
    have hb : b < 0 := neg_lt_zero.mpr ha
    have int (f : Wave) (h : Bulk.Reg f) :
        ContinuousOn (fun t => ∫ y in -t..b, f y) (uIcc a a⁻¹) := by
      intro t ht
      have nt := neg_lt_zero.mpr (pos ha hs ht)
      exact ((intervalIntegral.integral_hasDerivAt_left
        (h.mono (negInterval nt hb)).intervalIntegrable
        (h.stronglyMeasurableAtFilter isOpen_Iio (-t) nt)
        (h.continuousAt (Iio_mem_nhds nt))).scomp t
        (hasDerivAt_id' t).neg).continuousAt.continuousWithinAt
    have j (u v : Wave) : ContinuousOn (fun t =>
        turn (-t) u V.kernel.v F b - turn (-t) v V.kernel.u G b) (uIcc a a⁻¹) :=
      (continuousOn_const.mul (int _ (density_cont V.kernel.hv hf.reg))).sub
        (continuousOn_const.mul (int _ (density_cont V.kernel.hu hg.reg)))
    have k := (j V.kernel.u V.kernel.v).mul (continuousOn_const (c := shapeAt r m b))
    apply k.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩,upper_eq]
    rfl
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul z).intervalIntegrable


open Clock.InIn in
theorem read_top (V : Vacuum r m) (hm : m ≠ 0) {F G : Wave}
    (hf : Source F) (hg : Source G) : Reads (upperSurface V hf hg) 0 := by

  have hu := (free_control V.free hm (-1)).1
  have hv := (free_control V.negative hm (-1)).1
  have u := turns hu hv hf.late (InIn.density_cont V.negative hf.reg) (early V.negative V.negData hf)
  have v := turns hv hu hg.late (InIn.density_cont V.free hg.reg) (early V.free V.posData hg)
  obtain ⟨A,haA,bd⟩ := u.sub v
  have n : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with a ha using neg_lt_zero.mpr ha
  have k : Tendsto (shapeAt r m) future (𝓝 0) := by
    have p := late_surface r (-1) (by norm_num) (H := clockPower m) (soft_falls m)
    have q := late_surface r 1 (by norm_num) (H := clockPower m) (soft_falls m)
    rw [← sub_zero (0:ℂ)]
    exact p.sub q
  have d : Tendsto (fun a : ℝ => A * ‖shapeAt r m (-a)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := A)).mul (k.comp n).norm
  refine ⟨regular_top V hf hg,fun _ => 0,?_,tendsto_const_nhds⟩
  intro e he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ d
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  have pa := mem_Ioi.mp ha
  have la := mem_Iio.mp hs
  apply average_bound he pa la (mul_nonneg haA (norm_nonneg _))
  intro t ht
  rw [sampleAt,dite_eq_left ⟨pa,pos pa la ht⟩,upper_eq,norm_mul]
  rw [uIcc_of_le (la.trans ((one_lt_inv₀ pa).mpr la)).le] at ht
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply bd _ _ (neg_le_neg ht.1) (neg_le_neg la.le) (neg_lt_zero.mpr pa)
  simpa [pa.ne'] using mul_le_mul_of_nonneg_right ht.2 pa.le

end MWZ.Original.Bridge

