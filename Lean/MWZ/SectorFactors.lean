module
public import MWZ.SectorSlow
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Control both heavy frequencies and the time-dependent light and interaction factors. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable {b k m : ℝ}
def amp (k m : ℝ) (z : ℂ) : ℂ := envelope k m z
lemma amp_norm (k m : ℝ) (z : ℂ) : ‖amp k m z‖ = envelope k m z := by
  rw [amp,norm_real,LogPlane.envelope,Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _))]

theorem heavy (hk : 0<k) (hm : m≠0) : Slow b (amp k m) := by
  intro e he
  obtain ⟨c,hc,h⟩ := vanishing hk hm he 0
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h 1 one_pos)
  let A := fun xy : ℝ × ℝ => (xy.1:ℂ) + xy.2*I
  let F := fun z => exp (e*eta z) * amp k m z
  have hA : Continuous A := by unfold A; fun_prop
  have hF : Continuous F := by
    have u := (pos_diff k m).continuous.norm
    have v := (neg_diff k m).continuous.norm
    exact (show Continuous (fun z => exp (e*eta z)) by unfold eta; fun_prop).mul
      (continuous_ofReal.comp (u.max v))
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := b) (b := X)).prod
    (isCompact_Icc (a := -c) (b := c))).exists_bound_of_continuousOn (hF.comp hA).continuousOn
  filter_upwards [band (P := fun y => |y| < c)
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa)))] with θ ht
  refine ⟨max C 1,le_max_of_le_right zero_le_one,fun z hz hy => ?_⟩
  have t := ht z.im hy
  rcases le_total X z.re with a|a
  · apply le_max_of_le_right
    have l := hX _ a _ t
    simp only [pow_zero,one_mul,re_add_im] at l
    rw [norm_mul,amp_norm]
    exact l.le
  · apply le_max_of_le_left
    have l := hC (z.re,z.im) ⟨⟨hz,a⟩,abs_le.mp t.le⟩
    simpa only [Function.comp_apply,A,re_add_im,F] using l

lemma linear (k : ℝ) : Slow b (fun z => exp (I*k*eta z)) := by
  intro e he
  have h : ∀ᶠ y : ℝ in 𝓝 0, k*Real.sin y ≤ e/2 := by
    exact ((continuous_const.mul Real.continuous_sin).tendsto (0:ℝ)).eventually
      (ge_mem_nhds (by simp; positivity))
  filter_upwards [band h,cosine] with θ ht hy
  refine ⟨1,zero_le_one,fun z _ hz => ?_⟩
  rw [← Complex.exp_add,norm_exp,Real.exp_le_one_iff,add_re,sw_re]
  have l := mul_le_mul_of_nonneg_left (hy _ hz) he.le
  have r := mul_le_mul_of_nonneg_left (ht _ hz) (Real.exp_pos z.re).le
  have a := mul_le_mul_of_nonneg_left l (Real.exp_pos z.re).le
  simp only [eta,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,neg_re,neg_im,exp_im]
  linarith

lemma light (a : Bool) (j : Vec) (u : Bool) : Slow b (lamp a j u) := by
  unfold lamp
  apply Slow.mul
  · cases u
    · exact (fixed 1).add ((fixed _).mul ((fixed _).mul weakEta))
    · exact (fixed _).mul weakEta
  · apply (fixed _).mul
    cases a
    · simpa [Dyson.branchSign] using (linear (b:=b) (-mag j))
    · simpa [Dyson.branchSign] using (linear (b:=b) (mag j))

lemma phase (p : Model) (q : Bool) (A : ℂ) : Slow b (phaseAt p q A) := by
  apply (fixed _).mul
  apply Bdd.slow
  filter_upwards [band (P := fun y => |y| < 1)
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num)))] with θ ht
  refine ⟨Real.exp |p.l|,(Real.exp_pos _).le,fun z _ hz => ?_⟩
  rw [norm_exp,Real.exp_le_exp]
  have h : |p.l*z.im| ≤ |p.l| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ht _ hz).le
  cases q <;> simp <;> linarith [abs_le.mp h]

lemma metric (u : Bool) (i j : Vec) : Slow b (gg u i j) :=
  ((weakEta.pow 2).neg).mul (fixed _)

lemma coupling (p : Model) (S : Source) : Slow b (fun z => interaction p z S) := by
  cases S with
  | charged q x i j =>
    cases x
    · exact phase _ _ _
    · exact (phase _ _ _).mul (metric _ _ _)
  | mixing q x =>
    cases x
    · exact phase _ _ _
    · exact (phase _ _ _).mul weakEta.neg
  | current => exact (fixed _).mul weakEta.neg
  | contact => exact phase _ _ _
  | neutral => exact (fixed _).mul (metric _ _ _)
end MWZ.Sector
