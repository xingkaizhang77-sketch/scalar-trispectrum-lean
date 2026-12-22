module
public import MWZ.PulseGrowth
/-! Finite part of the actual exchange. The ordinary limit of the
unweighted sum exists, without any prescription on surface powers. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Fields
variable (p : Model) {i j : Vec} (hj : 0<mag j) {z : ℝ} (hz : z^2=p.m^2)

lemma explicit_residue (k : ℝ) : residue p k =
    -(I*(p.l:ℂ)*(1-p.c)*p.BG) * (k:ℂ)^2 * extNorm k ^ 2 := by
  have a := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [residue,Moving.W,Window.charge,ite_true,Bool.false_eq_true,ite_false,map_div₀,map_mul,
    map_sub,map_one,map_neg,conj_I,conj_ofReal,starRingEnd_self_apply]
  field_simp

theorem nonzero (hk : 0 < k) (hl : 0<p.l) (ha : p.α≠0) (hc : p.c≠1) :
    residue p k ≠ 0 := by
  have l := ofReal_ne_zero.mpr hl.ne'
  have K := ofReal_ne_zero.mpr hk.ne'
  have C : (1:ℂ)-p.c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.symm)
  have a : (p.α:ℂ)≠0 := ofReal_ne_zero.mpr ha
  have d : (p.m:ℂ)^2+9/4-p.l^2+3*ix p.l≠0 := by
    intro h
    have e := congrArg Complex.im h
    simp [ix,pow_two,mul_im] at e
    exact hl.ne' e
  rw [explicit_residue]
  unfold Model.BG χ extNorm
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero I_ne_zero l) C) (div_ne_zero a d))) (pow_ne_zero _ K))
    (pow_ne_zero _ (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ K))))

theorem branch (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l) (u b : Bool) :
    Join.First (fun w => exchange p hj (Flux.index_sq u p) b w +
      scaleF p b * surfacePower p (mag j) (index p.m u) (-w.a))
      (converted p j b (index p.m u)) := by
  have a := (account p hj b eq opp hl u).sub
    ((initial_limit p hj (Flux.index_sq u p) b).scale (scaleF p b))
  rw [mul_zero,sub_zero] at a
  apply a.change
  intro w _
  ring

theorem equal_weights (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l) (u : Bool) :
    Join.First (fun w => exchange p hj (Flux.index_sq u p) true w +
      exchange p hj (Flux.index_sq u p) false w)
      (sumAt (index p.m u) (Common.arm p j false)) := by
  rw [← unweighted]
  apply ((branch p hj eq opp hl u true).add (branch p hj eq opp hl u false)).change
  intro w _
  simp only [scaleF,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem sharp_branch (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l)
    (ha : p.α≠0) (hc : p.c≠1) (u b : Bool) (x : ℂ) :
    ¬ Join.First (exchange p hj (Flux.index_sq u p) b) x := by
  have g := branch p hj eq opp hl u b
  simp only [surfacePower, ← mul_assoc] at g
  have h : scaleF p b ≠ 0 := by
    have a := ofReal_ne_zero.mpr p.scale_pos.ne'
    cases b <;> simp [scaleF,Moving.phase,MWZ.sign,a]
  exact uncorrected (by norm_num [Δ,ix]) (mul_ne_zero h (nonzero p hj hl ha hc)) g x

end MWZ.Pulse
