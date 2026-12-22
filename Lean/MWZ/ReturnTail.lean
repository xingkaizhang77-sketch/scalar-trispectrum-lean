module
public import MWZ.ReturnJoint
/-! Near the future endpoint the lower surface involves the same massive mode on both SK paths. Subtract the identical particular bracket on the two paths before taking a limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split
variable (p : Model) (a b u : Bool) (hj : 0<mag j)

def reverseKernel (p : Model) (j : Vec) (a b u : Bool) (z : ℂ) :=
  (LogPlane.mix p b 0 false j u).f z * Ray.bad a (mag j) p.m z

lemma reverseDiff (p : Model) (j : Vec) (a b u : Bool) :
    Differentiable ℂ (reverseKernel p j a b u) :=
  (LogPlane.mix p b 0 false j u).diff.mul (bad_diff _ _ _)

def pair (p : Model) (j : Vec) (a u : Bool) (t : ℝ) :=
  prim (reverseKernel p j a true u) (LogPlane.edge t) +
  prim (reverseKernel p j a false u) (LogPlane.edge t)

include hj in
lemma source_edge (ht : t<0) :
    (t:ℂ)⁻¹ * (LogPlane.mix p b 0 false j u).f (LogPlane.edge t) =
      MWZ.sign b * (I*Split.source p (mag j) false u b t) / (t:ℂ)^4 := by
  have H := mix_real (restrictTo t t ht ht) p b 0 false hj ht u
  rw [mul_assoc,as_source p hj _ _ _ ht] at H
  simp only [LogPlane.switch,zero_mul,neg_zero,Real.exp_zero,ofReal_one,one_mul,node,
    Path.jac,straight] at H
  rw [←H]
  field_simp [ofReal_ne_zero.mpr ht.ne]

include hj in
lemma bad_real (ht : t<0) :
    let H := vacuumAt p hj
    Ray.bad a (mag j) p.m (LogPlane.edge t) =
      (if a then 1 else -I) * (if a then H.u else H.v) t := by
  let H := vacuumAt p hj
  cases a
  · change -I*(continueMode (mag j) p.m H.v H.dv (Real.log (-t))).1 = -I*H.v t
    rw [continue_real H.negative]
    simp only [dataAt,edge_time ht]
  · change (continueMode (mag j) p.m H.u H.du (Real.log (-t))).1 = 1*H.u t
    rw [continue_real H.free]
    simp only [dataAt,edge_time ht,one_mul]

include hj in
lemma cap_primitive (ht : t<0) :
    let H := vacuumAt p hj
    let M := if a then H.u else H.v
    let J := prim (reverseKernel p j a b u)
    J (LogPlane.edge t) - J (LogPlane.edge (-1)) = MWZ.sign b * (I*(if a then 1 else -I)) *
      ∫ x : ℝ in (-1:ℝ)..t, InIn.density M (Split.source p (mag j) false u b) x := by
  intro H M J
  have free : Free (mag j:ℂ) (Δ p.m) M (if a then H.du else H.dv) := by
    cases a
    · exact H.negative
    · exact H.free
  have r := density_cont free (regular p (mag j) false u b)
  rw [← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => J (LogPlane.edge x))
  · intro x hx
    have m : x<0 := negInterval (by norm_num) ht hx
    apply ((LogPlane.primitive (reverseDiff p j a b u) _).comp x (edge_der m)).congr_deriv
    rw [mul_comm _ (x:ℂ)⁻¹,reverseKernel,←mul_assoc,source_edge p b u hj m,bad_real p a hj m]
    unfold InIn.density M H
    ring
  · exact ((r.mono (negInterval (by norm_num) ht)).intervalIntegrable).const_mul _

include hj in
theorem paired_finite :
    ∃ c : ℂ, Tendsto (pair p j a u) future (𝓝 c) := by
  let H := vacuumAt p hj
  let M := if a then H.u else H.v
  have free : Free (mag j:ℂ) (Δ p.m) M (if a then H.du else H.dv) := by
    cases a
    · exact H.negative
    · exact H.free
  have m (s : Bool) := SoftRetarded.coeff_limit (Flux.field p false u (mag j))
    (Action.mu_pos p.principal).ne' free (regular p (mag j) false u s)
    (Flux.quad_source p false u (mag j) s) (show (-1:ℝ)<0 by norm_num)
  have z := (((m true).sub (m false)).const_mul (I*(if a then 1 else -I))).add_const
    (pair p j a u (-1))
  refine ⟨_,z.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have f := cap_primitive p a true u hj (mem_Iio.mp ht)
  have g := cap_primitive p a false u hj (mem_Iio.mp ht)
  simp only [MWZ.sign,ite_true,Bool.false_eq_true,ite_false] at f g
  unfold pair M H
  linear_combination -f - g
end MWZ.Return
