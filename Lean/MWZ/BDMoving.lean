module
public import MWZ.BDKick
import all Clock.CommonLate
/-! Control the difference of the two outer surfaces at the moving
upper limit, including the two slope jumps of the differentiated mixing. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (V : Vacuum r m)
open Clock.InIn
lemma time_pos {a t : ℝ} (ha : 0 < a) (h : t ∈ uIcc a a⁻¹) : 0 < t :=
  lt_of_lt_of_le (lt_min ha (inv_pos.mpr ha)) h.1
lemma impulse_zero {u du : Wave} (hu : Free r (Δ m) u du) (s : Sign)
    {N : ℝ} (h : ∀ x : ℝ, x < 0 → ‖u x/(x:ℂ)‖ ≤ N) {G : Wave}
    (z : Tendsto G future (𝓝 0)) :
    Reads (fun w => (impulse P r s u w.b - impulse P r s u w.a)*G w.b) 0 := by
  let I := impulse P r s u
  obtain ⟨U,hU,j⟩ := impulse_bound P (r := r) s u h
  have n : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with a ha using neg_lt_zero.mpr ha
  have d : Tendsto (fun a : ℝ => (U+U)*‖G (-a)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((z.comp n).norm.const_mul (U+U))
  refine ⟨?_,fun _ => 0,?_,tendsto_const_nhds⟩
  · intro e a _ ha _
    have v : ContinuousOn (fun t : ℝ => I (-t)) (uIcc a a⁻¹) :=
      (impulse_cont P hu s).comp continuous_neg.continuousOn
        (fun _ ht => neg_lt_zero.mpr (time_pos ha ht))
    apply ContinuousOn.intervalIntegrable
    apply ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      ((continuousOn_const (c := I (-a)) |>.sub v).mul (continuousOn_const (c := G (-a))))).congr
    intro t ht
    simp [sampleAt,ha,time_pos ha ht,I]
  intro e he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ d
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  have pa := mem_Ioi.mp ha
  apply average_bound he pa hs (by positivity)
  intro t ht
  rw [sampleAt,dite_eq_left ⟨pa,time_pos pa ht⟩,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add (j _ (neg_lt_zero.mpr pa))
    (j _ (neg_lt_zero.mpr (time_pos pa ht))))

def sharedEdge (w : Cutoffs) := out P V.kernel (C P w V.kernel) (D P w V.kernel) w.b

lemma one_whole (w : Cutoffs) (s : Sign) (u : Wave) :
    whole P w r s u = coupled P * OuterCut.inner w u (drive P.l r s.v s.sq)
      + (impulse P r s u w.b - impulse P r s u w.a) := by
  have eq : cu P r s u w.a w.b = coupled P * OuterCut.inner w u (drive P.l r s.v s.sq) := by
    rw [cu,OuterCut.inner,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [InIn.density,src,Pi.smul_apply,smul_eq_mul]
    ring
  rw [whole,eq]
  unfold impulse
  ring

set_option maxHeartbeats 800000 in
lemma shared_eq (w : Cutoffs) :
    sharedEdge P V w =
      (coupled P * (-I) * upperSurface V (leftSrc P.l r) (rightSrc P.l r) w +
       (-(coupled P * scale P m)) * CommonLate.edge V.kernel
         (drive P.l r (-1) (by norm_num)) (drive P.l r 1 (by norm_num)) w) +
      (impulse P r neg V.kernel.v w.b - impulse P r neg V.kernel.v w.a) * out P V.kernel 1 0 w.b +
      (impulse P r pos V.kernel.u w.b - impulse P r pos V.kernel.u w.a) * out P V.kernel 0 (-1) w.b := by
  rw [sharedEdge,C,D,one_whole,one_whole,upper_eq]
  simp only [out,freePair,edge,CommonLate.edge,OuterCut.upper,OuterCut.boundary,leg,neg,pos,
    surface,combined,Pi.mul_apply,Pi.sub_apply,junction,Clock.Bulk.turn,shapeAt,clockPower,OuterCut.inner,flux]
  ring

theorem shared_zero (hm : m ≠ 0) : Reads (sharedEdge P V) 0 := by
  obtain ⟨N,_,h⟩ := field_bound V hm
  have n (x : ℝ) (hx : x < 0) : ‖V.v x / (x:ℂ)‖ ≤ N := by
    simpa [Vacuum.v,norm_div,norm_mul] using h _ hx
  have a := (read_top V hm (leftSrc P.l r) (rightSrc P.l r)).scale (coupled P * (-I))
  have b := (CommonLate.edge_zero V hm (leftSrc P.l r) (rightSrc P.l r)).scale
    (-(coupled P * scale P m))
  have c := impulse_zero P V.negative neg n (out_zero P V.kernel 1 0 hm)
  have d := impulse_zero P V.free pos h (out_zero P V.kernel 0 (-1) hm)
  have e := (((a.add b).add c).add d)
  simp only [mul_zero,add_zero] at e
  apply reads_window e
  intro w _
  exact shared_eq P V w
end MWZ.Original.Bridge.Raw
