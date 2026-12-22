module
public import MWZ.SampleOrder
/-! The two Wightman weights remain distinct when moving the earlier integral into the SK sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed
variable {n m : ℕ} (i j : Vec) (q u : Bool)
def leftAt (z : Order.Tag) :=
  Tilt.sumEnd p (!q) i j (fun _ F r => Join.packet p u (Switch.integral w 0 F r)) z

lemma block_eq (b : Bool) (v : ℝ) :
    (∑ z : Order.Tag, Tilt.sumEnd p (!q) i j (fun _ F r => Switch.integral w 0 F r b v) z) =
      rawAt w p i j q b v := by
  have h : ∀ f : Signs 1 → ℂ, (∑ a, f a) = ∑ b : Bool, f ![b] := by
    intro f; rw [Late.splitSigns]; simp only [Late.emptySigns]; rfl
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Tilt.sumEnd,
    Bool.not_not,Switch.integral,Tilt.off,h,Late.split2,Fintype.sum_bool,rawAt,triplet,pairMoment]
  cases b <;> simp <;> abel

lemma left_total :
    (∑ z : Order.Tag, leftAt w p i j q u z) = Join.packet p u (rawAt w p i j q) := by
  conv_rhs =>
    unfold Join.packet
    enter [2,b]
    rw [← block_eq,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b z =>
    (amp 1 p.m b u * amp 1 p.m (!b) (!u)) * Tilt.sumEnd p (!q) i j
      (fun _ F r => Switch.integral w 0 F r (!b) (index p.m u)) z)]
  apply Finset.sum_congr rfl
  intro z _
  rcases z with x|⟨_|_,y⟩ <;> rfl

lemma factor (X Y : Block) :
    tensor (column 1 p.m u X) (column 1 p.m (!u) Y) false =
      Join.packet p u X * sumAt (index p.m (!u)) Y := by
  simp only [tensor,column,Join.packet,Bool.false_eq_true,ite_false,sumAt,Fintype.sum_bool,
    Bool.not_true,Bool.not_false]
  ring

lemma forward (F : Weight n) (G : Weight m) (i : Fin n) (j : Fin m) :
    pair w 0 δ F G i j false 1 p.m false u =
      Join.packet p u (Switch.integral w 0 F i) * Switch.signed w δ (index p.m (!u)) G j := by
  simp only [pair,first,last,Bool.false_eq_true,ite_false,zero_add,factor,Switch.sum_signed]

lemma reversed (F : Weight n) (G : Weight m) (i : Fin n) (j : Fin m) :
    pair w 0 δ F G i j true 1 p.m false u =
      Join.packet p (!u) (Switch.integral w 0 G j) * Switch.signed w δ (index p.m u) F i := by
  simp only [pair,first,last,ite_true,Bool.false_eq_true,ite_false,zero_add]
  rw [show true = !false from rfl, Split.swap,← Switch.sum_signed]
  simpa only [Bool.not_not] using factor p (!u) (Switch.integral w 0 G j) (Switch.integral w δ F i)

end MWZ.Sample
