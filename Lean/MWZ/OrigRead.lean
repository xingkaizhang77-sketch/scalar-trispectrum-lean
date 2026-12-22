module
public import MWZ.OrigOrdered

/-! Apply the same ordered convolution and cutoff prescription as in
Appendix A to the two pieces of the original cubic vertex. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge
open Clock.InIn
variable {r m : ℝ}

private theorem outer_mean (c : Cutoffs) (V : Vacuum r m) {F G : Wave}
    (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0) :
    Tendsto (fun e => ∫ T in Ioi (-c.a), weightAt e T *
      OuterCut.raw c V.kernel F G T c.b) (𝓝[>] 0) (𝓝 (CommonLate.common c V F G)) := by
  let q := OuterCut.source c r m F G - CommonLate.edge V.kernel F G c / (2*Δ m)
  have R : OuterCut.Reads (-c.a) (fun T _ => OuterCut.raw c V.kernel F G T c.b) q := by
    apply OuterCut.eval V
      (A := OuterCut.inner c V.kernel.u F - OuterCut.inner c V.kernel.u G)
      (B := OuterCut.inner c V.kernel.v F - OuterCut.inner c V.kernel.v G)
      (C := 0) (D := 0) (neg_pos.mpr c.ha) hm
    intro T ht
    apply Eventually.of_forall
    intro y
    rw [OuterCut.finite c V.kernel F G hab hf hg ht le_rfl c.hb]
    have e : OuterCut.boundary V.kernel 0 0 y = 0 := by simp [OuterCut.boundary,flux]
    rw [e]
    unfold OuterCut.lower q CommonLate.edge
    ring
  obtain ⟨L,k,_,h⟩ := R
  rw [CommonLate.common_eq c V F G hab hf hg hm,Triangle.outerValue_eq c V F G hab hf hg hm]
  apply h.congr
  intro e
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T hT
  rw [tendsto_nhds_unique (k T (mem_Ioi.mp hT).le) tendsto_const_nhds]

def drive (l r : ℝ) (s : ℂ) (hs : s^2=1) : Wave :=
  (l:ℂ) • (power (ix l)*vel (external r s hs).v)

lemma drive_eq (l r : ℝ) (s : ℂ) (hs : s^2=1) :
    drive l r s hs = CommonLate.velocitySource l r s hs 1 (-1/2) := by
  unfold drive CommonLate.velocitySource
  rw [show -2*(1:ℂ)*l*(-1/2) = l by ring]

lemma drive_ok (l r : ℝ) (s : ℂ) (hs : s^2=1) : Bulk.Reg (drive l r s hs) := by
  rw [drive_eq]
  exact (CommonLate.velocity_ok _ _ _ _ _ _).reg

def branches (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) (T : ℝ) :=
  let w := b.window 0 m
  projected w (external r (-1) (by norm_num))
    (Bulk.forward w V.kernel (drive l r 1 (by norm_num)))
    (drive_ok l r (-1) (by norm_num)) c l (-T) -
  projected w (external r 1 (by norm_num))
    (Bulk.backward w V.kernel (drive l r (-1) (by norm_num)))
    (drive_ok l r 1 (by norm_num)) c l (-T)

theorem branch_eval (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) {T : ℝ}
    (hab : b.a ≤ b.b) (h : -b.a ≤ T) :
    branches V c l b T = factor (Δ m) c l * OuterCut.raw b V.kernel
      (drive l r (-1) (by norm_num)) (drive l r 1 (by norm_num)) T b.b := by
  have a : -T ≤ (b.window 0 m).a := neg_le.mp h
  have g : (b.window 0 m).a ≤ (b.window 0 m).b := hab
  rw [branches,joined _ _ _ _ _ _ a g rfl,joined _ _ _ _ _ _ a g rfl,← mul_sub]
  rfl

def hard (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) :=
  -(4*(r:ℂ)^6) * limUnder (𝓝[>] 0)
    (fun e => ∫ T in Ioi (-b.a), weightAt e T * branches V c l b T)

theorem hard_eval (V : Vacuum r m) (hm : m ≠ 0) (c l : ℝ) (b : Cutoffs) (hab : b.a ≤ b.b) :
    hard V c l b = factor (Δ m) c l * CommonLate.commonDerivative l V 1 (-1/2) b := by
  let F := drive l r (-1) (by norm_num)
  let G := drive l r 1 (by norm_num)
  have u := outer_mean b V hab (drive_ok l r (-1) (by norm_num))
    (drive_ok l r 1 (by norm_num)) hm
  have v : Tendsto (fun e => ∫ T in Ioi (-b.a), weightAt e T * branches V c l b T)
      (𝓝[>] 0) (𝓝 (factor (Δ m) c l * CommonLate.common b V F G)) := by
    apply (u.const_mul (factor (Δ m) c l)).congr
    intro e
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -b.a))] with T ht
    rw [branch_eval V c l b hab (mem_Ioi.mp ht).le,mul_left_comm]
  rw [hard,v.limUnder_eq,mul_left_comm]
  dsimp only [F,G]
  rw [drive_eq,drive_eq]
  rfl

end MWZ.Original.Bridge
