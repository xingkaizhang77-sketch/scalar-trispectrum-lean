module
public import MWZ.EndRule
/-! Compare the two hard time variables at fixed current sign. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
lemma half_inv : Tendsto (fun t : ℝ => t⁻¹/2) atTop pos0 := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).div_const (2:ℝ)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using div_pos (inv_pos.mpr hx) (by norm_num)

include hl eq in
lemma continuous :
    ContinuousOn (fun t : ℝ => endAt damping t⁻¹ v (block p k l q a₀ y) 0) (Ioi 0) := by
  let S := Tilt.signedEnd v (block p k l q a₀ y) 0
  let L := Window.base Tilt.allTime 2
  obtain ⟨R⟩ := available p
  have i : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have j : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have g : AEStronglyMeasurable S L := by
    apply Tilt.meas
    exact fun w => on_box (continuousOn_finsetSum _ (fun a _ =>
      moment_reg v 0 (regular p hl q a₀ y) a w))
  have n := pure_int (regular p hl q a₀ y) (Tilt.arm_degrees R _ _).2
    (fun _ => double R hl hl i j q a₀ v y)
  intro t ht
  have u := mem_Ioi.mp ht
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := fun s : ℝ => fun x => damping s⁻¹ ‖x‖ * S x)
    (μ:=L) ?_ ?_ ((n _ (by positivity : 0<(4*t)⁻¹)).norm.const_mul 2) ?_
  · exact .of_forall fun s =>
      (show Continuous (fun x : Times 2 => damping s⁻¹ ‖x‖) by unfold damping; fun_prop).aestronglyMeasurable.mul g
  · filter_upwards [Ioo_mem_nhds (show 0<t from u) (show t<2*t by linarith)] with s hs
    refine .of_forall fun x => ?_
    rw [norm_mul,norm_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Past.upper (by positivity) _ (norm_nonneg _)
    have d := hs.1
    field_simp
    linarith [hs.2]
  · refine .of_forall fun x => ?_
    unfold damping
    have := u.ne'
    fun_prop

lemma sample_eq (k l : Vec) (w : Cutoffs) :
    ∑ a, Split.moment w (block p k l q a₀ y) 0 v a = pairMoment w p k l q y a₀ v := by
  rw [Late.split2]
  cases a₀ <;> simp [pairMoment,Split.moment,block,mask]

def mixedValue (k l : Vec) (q y a₀ : Bool) (v t : ℝ) :=
  Tilt.momentValue (t⁻¹/2) v (block p k l q a₀ y) 0

include eq hl in
theorem mixed : Transfer (fun w => pairMoment w p k l q y a₀ v)
    (mixedValue p k l q y a₀ v) := by
  let G := block p k l q a₀ y
  have j := matched p hl eq q y a₀ v
  have m := match_end v 0 (regular p (k:=k) hl q a₀ y) (growth p hl (eq.symm ▸ hl) q a₀ y)
  simp_rw [sample_eq] at m
  refine ⟨m.regular,fun t => t * endAt simple t⁻¹ v G 0,
    fun t => endAt damping t⁻¹ v G 0,?_,continuous p hl eq q y a₀ v,j.2,?_⟩
  · intro t ht
    have h := inv_pos.mpr ht
    have a := (m.error _ h).add (j.1 _ h)
    simp only [sub_add_cancel,zero_add] at a
    exact a
  · apply ((Branch.difference p hl eq q y a₀ v).comp half_inv).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),half_inv.eventually (Ioo_mem_nhdsGT one_pos)] with t ht hu
    rw [Function.comp_apply,(mixed_diff p (eq.symm ▸ hl) hl q y a₀ hu.1 hu.2.le).2,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ht.ne'),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
end MWZ.Branch
