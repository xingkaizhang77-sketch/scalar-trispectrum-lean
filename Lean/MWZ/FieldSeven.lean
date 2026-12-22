module
public import MWZ.FieldPast
/-! From the seven unreduced ordered terms of one hard end to the
rotated density, without evaluating any mixed moment. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

variable {i j : Vec} (hj : 0 < mag j) (w : Cutoffs) (b : Bool) (v : ℝ)

def rotated (x : ℝ) :=
  let U := Dyson.leg (mag j) b
  let G := (hard w p hj false false b).f + (hard w p hj false true b).f
  Bulk.power (Δ v) x/(x:ℂ)^4 *
    rot p (((mag j:ℂ)*x)^2) (X p x) (U.f x) (x*U.v x) (G x)

lemma lh (y : Bool) :
    IntervalIntegrable (lhs (Bulk.power (Δ v)) (Dyson.leg (mag j) b).v
      (hard w p hj false y b).f) volume w.a w.b := by
  have U := (Dyson.leg (mag j) b).cv
  have G := (hard w p hj false y b).cont
  have S : Bulk.Reg (Bulk.power (Δ v)) :=
    fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt
  have d : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  exact (((((d.pow 3).mul S).mul U).mul G).mono (negInterval w.ha w.hb)).intervalIntegrable

include hj in
lemma same_line (eq : mag i = mag j) (y : Bool) (hw : w.a ≤ w.b) :
    pairMoment w p j i false y b v = pairMoment w p i j false y b v := by
  have hi : 0<mag i := by rwa [eq]
  rw [ordered_line w p hw hi eq.symm,ordered_line w p hw hj eq]
  let F (r : ℝ) (h : 0<r) :=
    let L := (BD.Schlafli.vacuum h (m := p.m) (Action.mu_pos p.principal).ne').kernel
    let W := w.window 0 p.m
    let A := Split.source p r false y
    let G := W.solve (if b then Bulk.forward W L (A false) else backward W L (A true))
      (A b) (regular p r false y b)
    I * MWZ.sign b * multiplier p * ∫ x in w.a..w.b, lhs (Bulk.power (Δ v))
      (Dyson.leg r b).v G.f x
  exact (show ∀ (r s : ℝ) (hr : 0<r) (hs : 0<s), r=s → F r hr=F s hs from
    by intro r s hr hs h;subst s;rfl) _ _ hi hj eq

theorem seven (eq : mag i = mag j) (hz : i+j=0) (hw : w.a ≤ w.b) :
    rawAt w p i j false b v =
      scaleF p b * ∫ x in w.a..w.b, rotated p hj w b v x := by
  have hd : scalar i j = -mag j^2 := by
    rw [eq_neg_of_add_eq_zero_left hz,mag_square]
    simp [scalar,Finset.sum_neg_distrib]
  let W := w.window (Split.freq p false) v
  let U := Dyson.leg (mag j) b
  have h1 := (W.int (U.cf.mul U.cf)).const_mul (plainCoef p)
  have h2 := (W.int (ccross U U (scalar i j))).const_mul (gradCoef p false)
  have H := (h1.add h2).const_mul (I * MWZ.sign b)
  have K := ((lh p hj w b v true).add (lh p hj w b v false)).const_mul
    (I * MWZ.sign b * multiplier p)
  rw [rawAt,same_line p hj w b v eq true hw,same_line p hj w b v eq false hw,
    ordered_line w p hw hj eq,ordered_line w p hw hj eq,direct_three w p hw hj eq]
  unfold contact gradient
  dsimp only [Bulk.Window.avg]
  rw [← mul_add,← intervalIntegral.integral_add (lh p hj w b v true) (lh p hj w b v false),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 h2,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add K K]
  erw [← intervalIntegral.integral_add H (K.add K),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  simp [W,U,Cutoffs.window,rotated,scaleF,Moving.phase,rot,X,Split.freq,gradCoef,
    Window.charge,lhs,rhs,plainCoef,multiplier,Bulk.cross,contraction,hd,pair,ix]
  have a := ofReal_ne_zero.mpr p.scale_pos.ne'
  have n := ofReal_ne_zero.mpr (mem_Iio.mp (negInterval w.ha w.hb hx)).ne
  field_simp
  ring
end MWZ.Fields
