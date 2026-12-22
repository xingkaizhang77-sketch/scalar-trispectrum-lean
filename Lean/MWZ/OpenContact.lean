module
public import MWZ.OpenGap
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Late subtraction at fixed damping. The subtracted power has an oscillatory exponent, and its sign is determined by the vertex branch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open Clock.Bulk.SK
variable (v : ℝ) (a : Bool) (W : Cutoffs) (hb : -1 ≤ W.b)
  (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool) (hz : k+l=0)

def ctAt (l : Vec) (x : ℝ) :=
  Moving.phase a * plainCoef p * (extNorm (mag l)^2 * ((x:ℂ)^s (freq p q+v)/s (freq p q+v)))

include hl eq in
lemma subterm_cut {ε x : ℝ} (he : 0<ε) (ha : 0<x) (hs : x<1) :
    observation ((fun c => triplet c p k l q a v) + Branch.subterm p l q a v) ε x =
    observation (fun c => triplet c p k l q a v) ε x + damping ε x * ctAt v a p q l x := by
  have e {t : ℝ} (ht : 0<t) : sampleAt (Branch.subterm p l q a v) x t = ctAt v a p q l x := by
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩]
    simp only [Branch.subterm,ct,ctAt,neg_neg]
  have j : SK.Regular (Branch.subterm p l q a v) := by
    intro d b _ h h'
    have c : ContinuousOn (sampleAt (Branch.subterm p l q a v) b) (uIcc b b⁻¹) := by
      apply continuousOn_const (c:=ctAt v a p q l b) |>.congr
      intro y hy
      rw [sampleAt,dite_eq_left ⟨h,(lt_min h (inv_pos.mpr h)).trans_le hy.1⟩]
      simp only [Branch.subterm,ct,ctAt,neg_neg]
    exact ((show Continuous (InIn.weightAt d) by unfold InIn.weightAt;fun_prop).continuousOn.mul c).intervalIntegrable
  rw [Shared.add_eval (three_match v a p hl eq q).regular j he ha hs]
  congr 1
  rw [observation,average_ext ε x ha hs (G := fun _ => ctAt v a p q l x) (fun _ ht => e ht)]
  have i := (show Continuous (InIn.weightAt ε) by unfold InIn.weightAt;fun_prop).intervalIntegrable x x⁻¹ (μ := volume)
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := damping ε) (f' := fun t => -InIn.weightAt ε t)
    (fun t _ => damping_deriv ε t) i.neg
  rw [intervalIntegral.integral_neg] at z
  simp only [InIn.average,intervalIntegral.integral_mul_const]
  linear_combination -ctAt v a p q l x*z

include hl eq hz in
theorem trio_eval :
    Evaluates (fun e x => trio v a p q k l e x + ctAt v a p q l x) (Branch.fixed p l q a v) := by
  obtain ⟨_,L,h,r⟩ := Branch.direct_sample p hl eq hz q a v
  refine ⟨L,fun e he => ?_,r⟩
  have j := (three_match v a p hl eq q).error e he
  have g := (missing e (freq p q+v) he).const_mul (Moving.phase a * plainCoef p * extNorm (mag l)^2)
  have t := ((h e he).sub j).sub g
  rw [mul_zero,sub_zero,sub_zero] at t
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  unfold Branch.three
  rw [show (fun c => triplet c p k l q a v + Branch.subterm p l q a v c) =
    (fun c => triplet c p k l q a v) + Branch.subterm p l q a v from rfl,
    subterm_cut v a p hl eq q he hx.1 hx.2,ctAt]
  ring
end MWZ.OpenEnd
