module
public import MWZ.EvenTotal
/-! The jump contains only strip integrals. All branch-independent parts cancel exactly. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Late
variable {v : ℝ}
lemma inner_diff (ha : a<0) {z : ℝ × ℝ} (hz : z.1<0 ∧ z.2<0) (hv : v^2=p.m^2) :
    Trace.part p hj q u true ha v z - Trace.part p hj q u false ha v z =
    Trace.inner p hj q u false ha v z - Trace.inner p hj q u true ha v z := by
  simp only [Trace.part,Trace.inner,dite_eq_left hz,sub_eq _ p hj _ _ _ hv,
    Order.rest,Flux.contactRest,Flux.turnRest,pinch,restrictTo]
  ring

def legDiff (ha : a<0) (v : ℝ) (z : ℝ × ℝ) :=
  ∑ y, (Trace.inner p hj q y true ha v z - Trace.inner p hj q y false ha v z)

def stripKernel (ha : a<0) (z : ℝ × ℝ) :=
  ∑ y : Bool, let v := index p.m y
    Order.basis p y z.1 *
      (I * (plainCoef p * (Trace.contactRem p j q true v z - Trace.contactRem p j q false v z) +
       gradCoef p q * (Trace.gradRem p i j q true v z - Trace.gradRem p i j q false v z)) +
       I * multiplier p * (legDiff p q hj ha v z + legDiff p q hi ha v z))

lemma strip_eq (ha : a<0) {z : ℝ × ℝ} (hz : z.1<0 ∧ z.2<0) :
    Trace.smallPart p hi hj q true ha z - Trace.smallPart p hi hj q false ha z =
    stripKernel p q hi hj ha z := by
  rw [Trace.smallPart,Trace.smallPart,← Finset.sum_sub_distrib,stripKernel]
  refine Finset.sum_congr rfl fun y _ => ?_
  have m := Flux.index_sq y p
  simp only [← mul_sub,sub_sub_sub_cancel_right]
  apply congrArg (fun r => Order.basis p y z.1 * r)
  simp only [Trace.finite,legDiff,Fintype.sum_bool]
  linear_combination -I * multiplier p * (inner_diff p q true hj ha hz m) -
    I * multiplier p * (inner_diff p q false hj ha hz m) -
    I * multiplier p * (inner_diff p q true hi ha hz m) -
    I * multiplier p * (inner_diff p q false hi ha hz m)

def stripRow (ha : a<0) (k l : Vec) (e : ℝ) (x : ℝ × ℝ) :=
  against (R a x) (Tilt.tilt e (mask (bare p q k l) 0 true)) 0
    (fun _ t => stripKernel p q hi hj ha (x.1*t,x.1*x.2) / (x.1:ℂ)^(3/2:ℂ))

theorem strip_row (ha : a<0) (eq : mag i = mag j) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) (k l : Vec) :
    jump p q hi hj ha k l e x = stripRow p q hi hj ha k l e x := by
  rw [jump_eq _ _ _ _ _ hx eq,stripRow,against,against]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [box_mem (R a x)] with t ht
  have n := (ht 0 (mem_univ _)).2.trans_lt (R a x).hb
  have z : (x.1*t 0,x.1*x.2).1 < 0 ∧ (x.1*t 0,x.1*x.2).2 < 0 :=
    ⟨mul_neg_of_pos_of_neg hx.1 n,mul_neg_of_pos_of_neg hx.1 hx.2⟩
  simp only [val,Mean.normalized,← sub_div,window_eq ha hx.2]
  rw [← strip_eq _ _ _ _ _ z]
  rfl

end MWZ.Even
