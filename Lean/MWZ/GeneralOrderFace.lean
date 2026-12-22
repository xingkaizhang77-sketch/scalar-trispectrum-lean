module
public import MWZ.GeneralOrderJunction

/-! The same limit holds on the closing face, including all three
direct counterterms and both choices of the mixed hard leg. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum


variable (w : Cutoffs) (p : Model) (q a : Bool) (v : ℝ)
  {i j : ℝ → Vec} {x y : Vec} (h : Arm i j x y) (hw : w.a≤w.b)

lemma ext_limit (ey : 0<mag y) (g : Tendsto (fun s => mag (j s)) pos0 (𝓝 (mag y))) :
    Tendsto (fun s => extNorm (mag (j s))) pos0 (𝓝 (extNorm (mag y))) :=
  tendsto_const_nhds.div (((continuous_ofReal.continuousAt.tendsto.comp g).pow 3).const_mul 2)
    (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr ey.ne')))

lemma Arm.neg_left (h : Arm i j x y) : Arm (fun s => -i s) i (-x) x := by
  have d (z : Vec) : scalar (-z) z = -(mag z)^2 := by
    simp [scalar,mag_square,Finset.sum_neg_distrib]
  refine ⟨by simpa only [mag_flip] using h.hi,h.hi,?_,h.l,?_⟩
  · simpa only [mag_flip] using h.l
  · simp only [d]
    exact (h.l.pow 2).neg

include h in
lemma ct_limit :
    Tendsto (fun s => counterAt w p (i s) (j s) q a v) pos0
      (𝓝 (counterAt w p x y q a v)) :=
  ((((ext_limit h.hi h.l).const_mul (Moving.phase a)).mul (ext_limit h.hj h.r)).mul_const
    (plainCoef p)).mul_const (phaseAt w p q v)

include hw
lemma trace_converges (ey : 0<mag y) (g : Tendsto (fun s => mag (j s)) pos0 (𝓝 (mag y)))
    (z : Bool) :
    Tendsto (fun s => trace w p (j s) q z v) pos0 (𝓝 (trace w p y q z v)) := by
  rw [trace_value w p q z v ey]
  apply (trace_limit w p q z v ey g hw).congr'
  filter_upwards [g.eventually (lt_mem_nhds ey)] with s e
  exact (trace_value w p q z v e).symm

include h in
lemma edge_limit :
    Tendsto (fun s => edge w p (i s) (j s) q a v) pos0 (𝓝 (edge w p x y q a v)) := by
  have A := trace_converges w p q v hw h.hi h.l
  have B := trace_converges w p q v hw h.hj h.r
  exact ((((ext_limit h.hj h.r).pow 2).mul_const (phaseAt w p q v)).const_mul
    (Moving.phase a * (Split.endpoint p q v).u)).sub
    ((((B true).add (B false)).add ((A true).add (A false))).neg.div_const (2*Δ v) |>.const_mul
      (Moving.phase a * multiplier p))

include h in
lemma face_limit :
    Tendsto (fun s => face w p (i s) (j s) q a v) pos0 (𝓝 (face w p x y q a v)) :=
  (((edge_limit w p q a v h.swap.neg_left hw).add
    (edge_limit w p q a v h.neg_left hw)).const_mul (1/2:ℂ)).add
    ((ct_limit w p q a v h).sub (((ct_limit w p q a v h.swap.neg_left).add
      (ct_limit w p q a v h.neg_left)).const_mul (1/2:ℂ)))

lemma boundary_limit {X : ℝ → Mom} {K : Mom} (e : Near X K) :
    Tendsto (fun s => boundary w p (X s)) pos0 (𝓝 (boundary w p K)) := by
  unfold boundary terminal
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun u _ => ?_
  exact ((face_limit w p q true (index p.m u) e.1 hw).const_mul
    (deltaWeight p.m 1 u u)).mul (tendsto_finsetSum _ fun z _ =>
      right_limit w p e.2 (!q) (index p.m u) z)

end MWZ.GeneralOrder
