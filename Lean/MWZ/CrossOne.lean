module
public import MWZ.CrossRight
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k=mag l) (q y a : Bool) (v : ℝ)

lemma end_difference {G : Weight 1} (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (H : ∀ e : ℝ, 0<e → e≤1 → Integrable (Tilt.signed e v G 0) (Window.base Tilt.allTime 1)) :
    near (fun x => OpenEnd.right x.2 x.1 v G 0 - Tilt.momentValue x.1 v G 0) := by
  let ν := Window.base Tilt.allTime 1
  let U (x : ℝ × ℝ) := (Span.region x.2 1).indicator (Tilt.signed x.1 v G 0) - Tilt.signed x.1 v G 0
  have z : Tendsto (fun x => ∫ t, U x t ∂ν) Wedge.joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((H 1 one_pos le_rfl).norm.const_mul (Real.exp 1)) ?_
    · filter_upwards [Shore.eventual] with x hx
      have f := H _ hx.1.1 hx.1.2.le
      exact ((f.indicator (Shore.measure x.2 1)).sub f).aestronglyMeasurable
    · filter_upwards [Shore.eventual] with x hx
      filter_upwards [Tilt.support 1] with t ht
      by_cases r : t ∈ Span.region x.2 1
      · rw [show U x t = 0 by simp [U,r],norm_zero]
        positivity
      have j : x.2 < t 0 := lt_of_not_ge (fun h => r fun i _ => by fin_cases i;exact h)
      have l : Tilt.length t ≤ 1 := by
        simp only [Tilt.length,Fin.sum_univ_one,Real.norm_of_nonpos (ht 0).le]
        linarith [hx.2.1]
      have hn : 0 ≤ Tilt.length t := Finset.sum_nonneg fun _ _ => norm_nonneg _
      simp only [U,Pi.sub_apply,indicator_of_notMem r,zero_sub,norm_neg,Tilt.signed,norm_mul]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simp only [Tilt.switch,norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_add,Real.exp_le_exp,one_mul]
      linarith [mul_nonneg hx.1.1.le hn]
    · filter_upwards [Tilt.support 1] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [Wedge.bt.eventually (Shore.inside ht)] with x hx
      simp [U,hx]
  rw [integral_zero] at z
  apply z.congr'
  filter_upwards [Shore.eventual] with x hx
  have f := H _ hx.1.1 hx.1.2.le
  simp only [U,Pi.sub_apply]
  rw [integral_sub (f.indicator (Shore.measure _ _)) f,integral_indicator (Shore.measure _ _),
    restricted v hx.1.1 hx.2.2 hg u 0]
  rfl

include hl eq in
lemma direct_end (z : Option Bool) :
    near (fun x => OpenEnd.right x.2 x.1 v (Split.direct p k l q z) 0 -
      Tilt.momentValue x.1 v (Split.direct p k l q z) 0) := by
  have hk : 0<mag k := eq.symm ▸ hl
  have hg := fun W => direct_reg W p k l q z
  obtain ⟨P⟩ := available p
  have a : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have b : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  exact end_difference v hg (direct_growth p hl hk q z) fun _ he h =>
    Tilt.abs_moment he h hg (Tilt.arm_degrees P _ _).1
      (fun _ => Tilt.single P hl hl a b q v z)

end MWZ.Cross
