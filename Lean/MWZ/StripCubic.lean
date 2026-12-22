module
public import MWZ.StripMatch
/-! All earlier attachment signs. The only term through third order is homogeneous under common time dilations. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q y b : Bool) {a : ℝ}
variable (u : Bool)
def total (i j : Vec) : ℂ :=
  I * (plainCoef p * (2*extNorm (mag j)*legCoef (mag j))) +
  I * multiplier p * ((coef p q true (mag j) + coef p q false (mag j)) +
    (coef p q true (mag i) + coef p q false (mag i)))
def model (i j : Vec) (z : ℝ × ℝ) : ℂ :=
  ∑ u : Bool, Order.basis p u z.1 *
    mono (index p.m u + Split.freq p q) (total p q i j) z

lemma attach (ha : a<0) :
    let v := index p.m u
    rank 4 (fun z => Order.basis p u z.1 * (Even.legDiff p q hj ha v z -
      mono (v + Split.freq p q) (coef p q true (mag j) + coef p q false (mag j)) z)) := by
  intro v
  have f (y : Bool) := integrated p u (Split.freq p q) (mixed_regular p hj q y ha) (reg_mixed p hj q y ha)
  apply ((f true).add (f false)).same
  filter_upwards [lower.eventually self_mem_nhdsWithin, upper.eventually self_mem_nhdsWithin] with z x d
  have h : z.1<0 ∧ z.2<0 := ⟨x,d⟩
  simp only [Even.legDiff,Fintype.sum_bool,mixed_eq p hj q _ v h ha,mono,v]
  ring

set_option maxHeartbeats 700000 in
lemma piece (ha : a<0) :
    let v := index p.m u
    rank 4 (fun z => Order.basis p u z.1 *
      (I * (plainCoef p * (Trace.contactRem p j q true v z - Trace.contactRem p j q false v z) +
       gradCoef p q * (Trace.gradRem p i j q true v z - Trace.gradRem p i j q false v z)) +
       I * multiplier p * (Even.legDiff p q hj ha v z + Even.legDiff p q hi ha v z)) -
       Order.basis p u z.1 * mono (v+Split.freq p q) (total p q i j) z) := by
  intro v
  have f := (integrated p u (Split.freq p q) (direct_regular (mag j))
    (reg_direct (mag j))).scale (I*plainCoef p)
  have g := (integrated p u (Split.freq p q) (slope_regular (mag j) (scalar i j))
    (reg_slope (mag j) (scalar i j))).scale (I * gradCoef p q)
  have m := ((attach p hj q u ha).add (attach p hi q u ha)).scale (I*multiplier p)
  apply ((f.add g).add m).same
  filter_upwards [lower.eventually self_mem_nhdsWithin, upper.eventually self_mem_nhdsWithin] with z x d
  have h : z.1<0 ∧ z.2<0 := ⟨x,d⟩
  rw [direct_eq p q v h,slope_eq p q v h]
  simp only [total,mono,v]
  ring
theorem fourth (ha : a<0) :
    rank 4 (fun z => Even.stripKernel p q hi hj ha z - model p q i j z) := by
  simp only [Even.stripKernel,model,← Finset.sum_sub_distrib]
  simp only [Fintype.sum_bool]
  exact (piece p hi hj q true ha).add (piece p hi hj q false ha)

lemma model_reg (i j : Vec) : regular (model p q i j) := by
  intro d _
  unfold model
  apply continuousOn_finsetSum
  intro u _
  let r := index p.m u + Split.freq p q
  have f : Reg (fun t => osc r d - osc r t) :=
    (continuousOn_const (c:=osc r d)).sub (osc_reg r)
  exact ((osc_reg (-index p.m u)).mul continuousOn_const).mul
    (continuousOn_const.mul f)

lemma scale (i j : Vec) {t d h : ℝ} (hh : 0<h) (ht : t<0) (hd : d<0) :
    Mean.cycle p q h * model p q i j (h*t,h*d) = (h:ℂ)^3 * model p q i j (t,d) := by
  simp only [model,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have g : Mean.cycle p q h * ((h:ℂ)^(Δ (-index p.m u)) * (h:ℂ)^(Δ (index p.m u+Split.freq p q))) =
      (h:ℂ)^3 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
      show Δ (-index p.m u)+Δ (index p.m u+Split.freq p q) = ix (Split.freq p q) + ((3:ℕ):ℂ)
        by simp only [Δ,ix,ofReal_neg,ofReal_add];push_cast;ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),← mul_assoc,Mean.cancel p q hh,one_mul,cpow_natCast]
  simp only [Order.basis,mono,osc,Mean.expand _ hh ht,Mean.expand _ hh hd]
  rw [← g]
  ring
end MWZ.Strip
