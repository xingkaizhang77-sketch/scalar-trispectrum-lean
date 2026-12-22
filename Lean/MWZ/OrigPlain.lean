module
public import MWZ.OrigPast
import all MWZ.OrigRead
import all Clock.OuterCutLimit
import all Clock.OuterCut

/-! Undo the finite-endpoint subtraction. The input to the final
ratios is the ordinary, unsubtracted original cubic current. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge
open CommonLate
variable {r m : ℝ}

def ordinary {k z t : ℂ} {F : Wave} (w : Clock.Bulk.Window z t) (U : Leg) (L : Kernel k z)
    (hf : Reg F) (c l p : ℝ) :=
  let R := OuterCut.frozen w.a w.b L F w.a
  let G := w.solve L F hf
  (∫ x in p..w.a, vertex U z c l R.f R.v x) +
  (∫ x in w.a..w.b, vertex U z c l G.f G.v x)

def plain (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) (T : ℝ) :=
  let w := b.window 0 m
  ordinary w (external r (-1) (by norm_num))
    (Bulk.forward w V.kernel (drive l r 1 (by norm_num)))
    (drive_ok l r (-1) (by norm_num)) c l (-T) -
  ordinary w (external r 1 (by norm_num))
    (Bulk.backward w V.kernel (drive l r (-1) (by norm_num)))
    (drive_ok l r 1 (by norm_num)) c l (-T)


theorem leftSrc (l r : ℝ) : Source (drive l r (-1) (by norm_num)) := by
  rw [drive_eq]
  exact velocity_ok _ _ _ _ _ _
theorem rightSrc (l r : ℝ) : Source (drive l r 1 (by norm_num)) := by
  rw [drive_eq]
  exact velocity_ok _ _ _ _ _ _

def low (b : Cutoffs) (V : Vacuum r m) (F G : Wave) :=
  Past.initial V.kernel (OuterCut.inner b V.kernel.u F - OuterCut.inner b V.kernel.u G)
    (OuterCut.inner b V.kernel.v F - OuterCut.inner b V.kernel.v G)

theorem split_raw (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) (T : ℝ) :
    plain V c l b T = branches V c l b T +
      I*(low b V (drive l r (-1) (by norm_num)) (drive l r 1 (by norm_num)) T -
        upperSurface V (leftSrc l r) (rightSrc l r) b) := by
  have d := OuterCut.past_data b V.kernel (drive l r (-1) (by norm_num))
    (drive l r 1 (by norm_num)) (-T)
  dsimp only [plain,branches,ordinary,projected,upperSurface,low,Past.initial,
    surface,combined,Pi.mul_apply,Cutoffs.window]
  dsimp only [Cutoffs.window] at d
  rw [d.1,d.2.2.1]
  ring

open Clock.InIn in
private theorem outer_int (c : Cutoffs) (V : Vacuum r m) {F G : Wave}
    (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0)
    {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun T => weightAt e T * OuterCut.raw c V.kernel F G T c.b) (Ioi (-c.a)) := by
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
  obtain ⟨L,k,g,_⟩ := R
  apply (g e he).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T hT
  rw [tendsto_nhds_unique (k T (mem_Ioi.mp hT).le) tendsto_const_nhds]


open Clock.InIn

def endpoint (V : Vacuum r m) (c l : ℝ) (b : Cutoffs) :=
  -(4*(r:ℂ)^6) * limUnder (𝓝[>] 0)
    (fun e => ∫ T in Ioi (-b.a), weightAt e T * plain V c l b T)

theorem endpoint_eq (V : Vacuum r m) (hm : m ≠ 0) (c l : ℝ)
    (b : Cutoffs) (hab : b.a ≤ b.b) :
    endpoint V c l b = hard V c l b +
      (4*(r:ℂ)^6*I) * upperSurface V (leftSrc l r) (rightSrc l r) b := by
  let F := drive l r (-1) (by norm_num)
  let G := drive l r 1 (by norm_num)
  let A := OuterCut.inner b V.kernel.u F - OuterCut.inner b V.kernel.u G
  let B := OuterCut.inner b V.kernel.v F - OuterCut.inner b V.kernel.v G
  let H := upperSurface V (leftSrc l r) (rightSrc l r) b
  let R := -b.a
  have hR : 0 < R := neg_pos.mpr b.ha
  let q := factor (Δ m) c l
  have d : Tendsto (fun e => ∫ T in Ioi R, weightAt e T)
      (𝓝[>] 0) (𝓝 1) := by
    have t : Tendsto (fun e => damping e R) (𝓝[>] 0) (𝓝 1) := by
      have k : Continuous (fun e => damping e R) := by unfold damping; fun_prop
      simpa [damping] using (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with e he using (OuterCut.weight_mass hR he).symm
  have hf : Bulk.Reg F := (leftSrc l r).reg
  have hg : Bulk.Reg G := (rightSrc l r).reg
  have p := ((outer_mean b V hab hf hg hm).const_mul q).add
    (((Past.initial_zero V A B hR).sub (d.mul_const H)).const_mul I)
  rw [one_mul,zero_sub] at p
  have t : Tendsto (fun e => ∫ T in Ioi R, weightAt e T * plain V c l b T)
      (𝓝[>] 0) (𝓝 (q * CommonLate.common b V F G + I * -H)) := by
    apply p.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have i := outer_int b V hab hf hg hm (mem_Ioi.mp he)
    have j := Past.initial_int V A B hR (mem_Ioi.mp he)
    have k := (OuterCut.weight_int hR (mem_Ioi.mp he)).mul_const H
    rw [← integral_const_mul,← integral_mul_const,← integral_sub j k,
      ← integral_const_mul]
    refine (integral_add (i.const_mul q) ((j.sub k).const_mul I)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := R))] with T ht
    simp only [Pi.sub_apply]
    rw [split_raw,branch_eval V c l b hab (mem_Ioi.mp ht).le]
    change q * (weightAt e T * OuterCut.raw b V.kernel F G T b.b) +
      I * (weightAt e T * low b V F G T - weightAt e T * H) =
      weightAt e T * (q * OuterCut.raw b V.kernel F G T b.b + I * (low b V F G T - H))
    ring
  rw [endpoint,t.limUnder_eq,hard_eval V hm c l b hab]
  have eq : commonDerivative l V 1 (-1/2) b = -(4*(r:ℂ)^6)*CommonLate.common b V F G := by
    dsimp only [F,G]
    rw [drive_eq,drive_eq]
    rfl
  rw [eq]
  dsimp only [H,q]
  ring

theorem raw_reads (V : Vacuum r m) (hm : m ≠ 0) (c l : ℝ) {y : ℂ}
    (k : Reads (hard V c l) y) : Reads (endpoint V c l) y := by
  have h := k.add ((read_top V hm (leftSrc l r) (rightSrc l r)).scale (4*(r:ℂ)^6*I))
  rw [mul_zero,add_zero] at h
  apply reads_window h
  intro b hab
  exact endpoint_eq V hm c l b hab

end MWZ.Original.Bridge

