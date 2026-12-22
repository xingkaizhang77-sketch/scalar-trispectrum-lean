module
public import MWZ.AttachConvolution
/-! Take the outer cutoff limits after summing the ordered inner branches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window
variable {p : Model} {v r : ℝ} {c : Cutoffs} {F : Bool → Wave} {A : ℂ} {W : Bool → Wave}

def slice (W : Bool → Wave) (T y : ℝ) :=
  (∫ x in -T..y, (-1/(x:ℂ))^4 * W true x) + (∫ x in -T..y, (-1/(x:ℂ))^4 * W false x)

def sweep (c : Cutoffs) (W : Bool → Wave) :=
  limUnder (𝓝[>] 0) (fun e => ∫ T in Ioi (-c.a),
    InIn.weightAt e T * limUnder future (slice W T))

lemma slice_eq (V : Vacuum r v) {T y : ℝ} (ht : 0<T) (hy : y<0)
    (hw : ∀ a x, x<0 → W a x = A * MWZ.sign a * vel (Dyson.leg r a).v x *
      Bulk.power (Δ v) x * kernel V c F a x) :
    slice W T y = A * OuterCut.raw c V.kernel (F true) (F false) T y := by
  rw [slice,OuterCut.raw]
  rw [mul_sub,sub_eq_add_neg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;>
    have l : x<0 := InIn.negInterval (neg_neg_of_pos ht) hy hx
  all_goals
    simp only [hw _ x l,kernel,Dyson.leg,Dyson.branchSign,MWZ.sign,lhs,Cutoffs.window,vel,
      Bool.false_eq_true,ite_false,ite_true]
    have n := ofReal_ne_zero.mpr l.ne
    field_simp

lemma sweep_eq (V : Vacuum r v) (hn : v ≠ 0) (hc : c.a≤c.b)
    (hf : ∀ a, Bulk.Reg (F a))
    (hw : ∀ a x, x<0 → W a x = A * MWZ.sign a * vel (Dyson.leg r a).v x *
      Bulk.power (Δ v) x * kernel V c F a x) :
    sweep c W = A * Triangle.outerValue c V (F true) (F false) := by
  rw [Triangle.outerValue_eq c V _ _ hc (hf true) (hf false) hn]
  obtain ⟨L,u,_,s⟩ := OuterCut.cut c V _ _ hc (hf true) (hf false) hn
  apply Tendsto.limUnder_eq
  apply (s.const_mul A).congr'
  refine .of_forall fun e => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T ht
  have k := (mem_Ioi.mp ht).le
  have t : Tendsto (slice W T) future (𝓝 (A * L T)) := by
    apply ((u T k).const_mul A).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (slice_eq V ((neg_pos.mpr c.ha).trans_le k) hy hw).symm
  rw [t.limUnder_eq]
  ring
end MWZ.Attach
