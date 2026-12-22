module
public import MWZ.SpanTags
/-! Removal on every fixed physical window. This result does not
interchange removal with the limit in the ratio of hard momenta. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  (q : Bool) {n : ℕ} {e h : ℝ}

lemma contraction {x : ℝ} (u : 0 ≤ e) (v : 0 ≤ x) : ‖damping e x‖ ≤ 1 := by
  rw [damping,norm_mul,norm_exp,mul_re,neg_re,ofReal_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,norm_real,norm_real,Real.norm_of_nonneg u,Real.norm_of_nonneg v,add_comm]
  exact Real.add_one_le_exp _

lemma removal {G : Weight n} {B : Bool → Wave} (r : Fin n) (u : acceptable w G)
    (v : ∀ b, ContinuousOn (B b) (Icc w.a w.b)) :
    Tendsto (fun e => against w (damp e G) r B) (𝓝[>] 0) (𝓝 (against w G r B)) := by
  apply tendsto_finsetSum
  intro z _
  let F := fun y : Times n => G z y * B (z r) (y r)
  have g : Integrable F (Window.base (window w) n) :=
    on_box ((u z).mul ((v _).comp (continuous_apply r).continuousOn (fun _ j => j r (mem_univ _))))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g.norm ?_
  · refine .of_forall fun e => ?_
    exact (on_box ((reg w G u e z).mul ((v _).comp (continuous_apply r).continuousOn
      (fun _ j => j r (mem_univ _))))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    apply Eventually.of_forall
    intro y
    change ‖damp e G z y * B (z r) (y r)‖ ≤ ‖F y‖
    rw [damp,mul_assoc,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (contraction (mem_Ioi.mp he).le (norm_nonneg _))
  · apply Eventually.of_forall
    intro y
    have c : Continuous (fun e => damp e G z y * B (z r) (y r)) := by
      unfold damp damping
      fun_prop
    simpa [damp,damping] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
include hk hl in
theorem fixed (hh : 0<h) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun e => moved w p hi hj q e k l z h) (𝓝[>] 0)
      (𝓝 (outsideTag (phys w hh) p (Mean.up h k) (Mean.up h l) (!q) z
        (Trace.residual p hi hj q (phys w hh)))) := by
  have r : Tendsto (fun e => e/h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const h
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hh
  have v (b : Bool) := Mean.residual_cont (phys w hh) p hi hj q b eq
  rcases z with x|⟨_|_,y⟩ <;> simp only [moved,physical,dite_eq_left hh,outsideTag]
  · exact (removal _ 0 (direct_reg _ p _ _ _ _) v).comp r
  · exact (removal _ 0 (mix_reg _ p _ _ (Mean.pos hh hl) _ _) v).comp r
  · exact (removal _ 0 (mix_reg _ p _ _ (Mean.pos hh hk) _ _) v).comp r
end MWZ.Span
