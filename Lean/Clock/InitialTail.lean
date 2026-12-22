module
public import Clock.InitialFamily
/-! Abel average of the initial surface over T≥1. Its uniform O(√ε)
bound holds at the folded configuration x=r as well. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

variable (l : ℝ) {r m s : ℝ} {u du v dv : Wave}

theorem branch_bound (a : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hs : s^2=1) :
    ∃ K : ℝ, ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ x ∈ Icc r a,
      ‖∫ T in Ioi (1:ℝ), weightAt e T * (single m x s u du T * C l r v (-T) 0)‖ ≤
        K * Real.sqrt e := by
  obtain ⟨_,_,f⟩ := part_fast (a := a) l hu bd hv bg hr hm hs
  obtain ⟨_,hg,g⟩ := part_fast (a := a) l hu bd hv bg hr hm ((neg_sq s).trans hs)
  obtain ⟨_,hj,j⟩ := part_slow (a := a) l hu bd hv bg hr hm hs
  obtain ⟨A,hA⟩ := slow_bound m hj
  obtain ⟨B,hB⟩ := fast_bound m hr hg
  refine ⟨A+B,fun e he he' x hx => ?_⟩
  simp_rw [resolve l m x e _ u du v hr hs]
  rw [integral_add ((f x hx).integrable m _ he) ((g x hx).integrable m _ he),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA e _ _ he he' (j x hx))
    (hB e _ _ he he' (freq_bound hr hs hx.1) (g x hx)))

variable (p q : ℝ) (V : Vacuum r m)

theorem lower_bound (hm : m ≠ 0) :
    ∃ K : ℝ, ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ x ∈ Icc r (p+q),
      ‖∫ T in Ioi (1:ℝ), weightAt e T * lower l p q V x T 0‖ ≤ K * Real.sqrt e := by
  have neg : BDData r (-(-1)) V.u V.du := by simpa using V.posData
  obtain ⟨A,hA⟩ := branch_bound l (p+q) V.free V.posData V.negative V.negData
    V.pos hm (by norm_num)
  obtain ⟨B,hB⟩ := branch_bound l (p+q) V.negative V.negData V.free neg
    V.pos hm (by norm_num)
  let k := 8*((p:ℂ)*q*r)^2 * extNorm p * extNorm q
  refine ⟨‖k‖*(A+B),fun e he he' x hx => ?_⟩
  have a := branch_integrable l V.free V.posData V.negative V.negData V.pos hm
    (by norm_num) hx.1 he
  have b := branch_integrable l V.negative V.negData V.free neg V.pos hm
    (by norm_num) hx.1 he
  have eq (T : ℝ) (A B : ℂ) :
      weightAt e T * ((8*((p:ℂ)*q*r)^2 * extNorm p * extNorm q)*(A-B)) =
      k*(weightAt e T*A-weightAt e T*B) := by unfold k;ring
  simp only [lower,eq]
  rw [integral_const_mul,integral_sub a b,norm_mul,mul_assoc ‖k‖,add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hA e he he' x hx) (hB e he he' x hx))) (norm_nonneg _)

theorem lower_tail (hm : m ≠ 0) :
    TendstoUniformlyOn (fun e x => ∫ T in Ioi (1:ℝ), weightAt e T * lower l p q V x T 0)
      (fun _ => 0) (𝓝[>] 0) (Icc r (p+q)) := by
  obtain ⟨K,hK⟩ := lower_bound l p q V hm
  exact uniform_of_sqrt hK

end Clock.Bulk.SK.Initial
