module
public import MWZ.ExchangeChargedVertex
/-! Freeing the matching point. Transport the Abel endpoint
to an arbitrary negative time by a compact interval identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel

variable {U F : ℝ → Wave} {M : Wave} {x e : ℝ} {s : Set ℝ}
lemma weighted_int (i : IntegrableOn M s) (he : 0<e) :
    IntegrableOn (fun y => damping e |y| * M y) s := by
  apply i.norm.mono'
  · exact ((show Continuous (fun y : ℝ => damping e |y|) by unfold damping;fun_prop).aestronglyMeasurable.mul
      i.aestronglyMeasurable)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Span.contraction he.le (abs_nonneg _))

lemma weighted_zero (i : IntegrableOn M s) :
    Tendsto (fun e => ∫ y in s, damping e |y| * M y) pos0 (𝓝 (∫ y in s, M y)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun e => ((show Continuous (fun y : ℝ => damping e |y|) by
      unfold damping;fun_prop).aestronglyMeasurable.mul i.aestronglyMeasurable)) ?_ i.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Span.contraction (mem_Ioi.mp he).le (abs_nonneg _))
  filter_upwards with y
  have c : Continuous (fun e : ℝ => damping e |y| * M y) := by unfold damping;fun_prop
  simpa [damping] using c.continuousAt.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto

lemma carry (t : Takes U F) {q : ℝ} (c : Reg (density (U q) (F q))) (hx : x<0) :
    (∀ e : ℝ, 0<e → IntegrableOn (fun y => damping e |y| * density (U q) (F q) y) (Iic x)) ∧
    Tendsto (weighted (U q) (F q) x) pos0 (𝓝 (primi (U q) (F q) x)) ∧
    primi (U q) (F q) x = primi (U q) (F q) (-1) +
      ∫ y in (-1:ℝ)..x, density (U q) (F q) y := by
  have i := (c.mono (negInterval neg_one_lt_zero hx)).intervalIntegrable (μ:=volume)
  have j (e : ℝ) (he : 0<e) : IntegrableOn
      (fun y => damping e |y| * density (U q) (F q) y) (Iic x) := by
    rcases le_total x (-1) with h|h
    · exact t.int q x h e he
    rw [← Iic_union_Ioc_eq_Iic h]
    exact (t.int _ _ le_rfl e he).union (weighted_int i.1 he)
  have g := (t.release q (-1) le_rfl).add ((weighted_zero i.1).sub (weighted_zero i.2))
  have w : Tendsto (weighted (U q) (F q) x) pos0
      (𝓝 (primi (U q) (F q) (-1) + ∫ y in (-1:ℝ)..x, density (U q) (F q) y)) := by
    apply g.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have a := intervalIntegral.integral_Iic_sub_Iic (t.int q _ le_rfl e he) (j _ he)
    rw [intervalIntegral] at a
    rw [← a,weighted,weighted]
    ring
  exact ⟨j,by rw [primi,w.limUnder_eq]; exact w,w.limUnder_eq⟩
end MWZ.ExchangeCharged
