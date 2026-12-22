module
public import MWZ.MeanResult
/-! Continuity of the contracted ordered vertices, including on the
moving boundary of the ordering region. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q b : Bool) {n : ℕ} {G : Weight n}

lemma kernel_cont (a : Bool) :
    ContinuousOn (fun r : Times 2 => Order.kernel p.m a (r 0) b (r 1)) (box w 2) := by
  apply (Order.reg w p.m false ![a,b] 0 1).congr
  intro r _
  exact (change_order p.m false a b (r 0) (r 1)).symm

lemma acting (r : Fin n) (h : acceptable w G) :
    ContinuousOn (act w p.m G r b) (Icc w.a w.b) := by
  unfold act
  apply continuousOn_finsetSum
  intro a _
  obtain ⟨M,hm⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).exists_bound_of_continuousOn
    (kernel_cont w p b (a r))
  let f := fun t x => G a x * Order.kernel p.m (a r) (x r) b t
  refine continuousOn_of_dominated (F := f) ?_ ?_ ((on_box (h a)).norm.mul_const M) ?_
  · intro t ht
    exact (on_box ((h a).mul ((regularKernel w p (a r) b ht).comp
      (continuous_apply r).continuousOn (fun _ hx => hx r (mem_univ _))))).aestronglyMeasurable
  · intro t ht
    filter_upwards [box_mem w] with x hx
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm ![x r,t] (by
      intro k _
      fin_cases k
      · exact hx r (mem_univ _)
      · exact ht)) (norm_nonneg _)
  · filter_upwards [box_mem w] with x hx
    have e : Continuous (fun t : ℝ => (![x r,t] : Times 2)) := by
      apply continuous_pi
      intro k
      fin_cases k
      · exact continuous_const
      · exact continuous_id
    have g : MapsTo (fun t : ℝ => (![x r,t] : Times 2)) (Icc w.a w.b) (box w 2) := by
      intro t ht k _
      fin_cases k
      · exact hx r (mem_univ _)
      · exact ht
    exact ((kernel_cont w p b (a r)).comp e.continuousOn g).const_mul (G a x)

lemma power (z : ℂ) : ContinuousOn (Bulk.power z) (Icc w.a w.b) :=
  fun t ht => (power_deriv z t (ht.2.trans_lt w.hb)).continuousAt.continuousWithinAt

include hi hj in
lemma clean_cont (e : mag i = mag j) (x : Tag) :
    ContinuousOn (clean w p i j q x b) (Icc w.a w.b) := by
  have f : ContinuousOn (field w p i j q x b) (Icc w.a w.b) := by
    unfold field
    simp only [Fintype.sum_bool]
    exact ((power w _).const_mul _).add ((power w _).const_mul _)
  have g : ContinuousOn (inside w p i j q x b) (Icc w.a w.b) := by
    rcases x with a|⟨_|_,y⟩
    · exact acting w p b 0 (direct_reg w p i j q a)
    · exact acting w p b 0 (mix_reg w p i j hj q y)
    · exact acting w p b 0 (mix_reg w p j i hi q y)
  exact (g.sub f).congr fun _ ht => (at_time w p hj q b ht e x).symm

lemma residual_cont (e : mag i = mag j) :
    ContinuousOn (Trace.residual p hi hj q w b) (Icc w.a w.b) := by
  have f : ContinuousOn (Trace.emitted p (Flux.atStart p hj q w.a) b) (Icc w.a w.b) := by
    unfold Trace.emitted
    simp only [Fintype.sum_bool]
    exact ((power w _).const_mul _).add ((power w _).const_mul _)
  have g : ContinuousOn (fun t => ∑ x : Tag, clean w p i j q x b t) (Icc w.a w.b) :=
    continuousOn_finsetSum _ fun x _ => clean_cont w p hi hj q b e x
  exact (g.add f).congr fun t ht => by
    simp only [Pi.add_apply,Trace.at_vertex p hi hj q b w e ht.2,sub_add_cancel]
end MWZ.Mean
