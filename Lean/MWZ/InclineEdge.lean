module
public import MWZ.InclinePath
import all Clock.BDModeArcs
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! Identify the straight edge with the model source, including the light-leg polynomial, the heavy mode and the Jacobian. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

open MWZ.Window MWZ.Window.Split
variable (p : Model) {k : ℝ} (H : Vacuum k p.m) (q y : Bool)
def timeAt (k x : ℝ) := -(Real.exp x)/k
lemma time_lt (hk : 0 < k) (x : ℝ) : timeAt k x < 0 := time_neg hk x

def normal (k : ℝ) (q y : Bool) :=
  -(k:ℂ)^(BD.a (Split.freq p q)) * (exp (Real.pi*Flux.chem p q/2)/S) * srcCoef p q y / 2

lemma light_poly {t : ℝ} (ht : t < 0) :
    -((t:ℂ)*density H.u (Split.source p k q y false) t) =
      (Bulk.power (3/2) t * Bulk.power (ix (-Flux.chem p q)) t/t/k) *
      (exp (I*↑(-k*t:ℝ)) * outgoing p.m (-k*t)) * srcCoef p q y / 2 *
      (if y then 1 else (1+I*k*t)/(I*k*t)^2) := by
  have tn := ofReal_ne_zero.mpr ht.ne
  have kn := ofReal_ne_zero.mpr H.pos.ne'
  rw [density,(mode_eq H.pos (Action.mu_pos p.principal).ne' H.free H.field).1 ht]
  cases y <;> simp only [Schlafli.mode,Split.source,Flux.chem,neg_neg,ite_true,
    Bool.false_eq_true,ite_false,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,vel,Dyson.leg,
    Dyson.branchSign,Bulk.external,Bulk.light,plane,extNorm,mul_one,one_mul,ofReal_mul,ofReal_neg,neg_mul,mul_neg]
  all_goals field_simp; ring_nf
  · rw [show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul],I_sq]; ring!
  · ring!

lemma elem (x : ℝ) :
    -(timeAt k x • density H.u (Split.source p k q y false) (timeAt k x)) =
      normal p k q y * raw (Flux.chem p q) p.m y (x+edge*I) := by
  have e := time_lt H.pos x
  have h : -k * timeAt k x = Real.exp x := by unfold timeAt; field_simp [H.pos.ne']
  have z : exp ((x:ℂ)+edge*I) = I*k*timeAt k x := by
    rw [exp_add,edge,ofReal_neg,ofReal_div,ofReal_ofNat,neg_mul,exp_neg,
      exp_pi_div_two_mul_I,inv_I,← ofReal_exp,← h,ofReal_mul,ofReal_neg]
    ring
  rw [real_smul,light_poly p H q y e,phase_convert (Flux.chem p q) e H.pos,h,
    raw,weight,z,normal]
  have u := phase_axis (Flux.chem p q) p.m x
  rw [show BD.a (Split.freq p q) = BD.a (-Flux.chem p q) by simp [Flux.chem]]
  unfold edge
  linear_combination (k:ℂ)^(BD.a (-Flux.chem p q)) * srcCoef p q y / 2 *
    (if y then 1 else (1+I*k*timeAt k x)/(I*k*timeAt k x)^2) * u

lemma real_edge (a b : ℝ) :
    (∫ t in timeAt k b..timeAt k a, density H.u (Split.source p k q y false) t) =
      normal p k q y * ∫ x : ℝ in a..b, raw (Flux.chem p q) p.m y (x+edge*I) := by
  have d (x : ℝ) (_ : x ∈ uIcc a b) : HasDerivAt (timeAt k) (timeAt k x) x :=
    (Real.hasDerivAt_exp x).neg.div_const k
  have c : ContinuousOn (timeAt k) (uIcc a b) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have j : ContinuousOn (density H.u (Split.source p k q y false)) (timeAt k '' uIcc a b) := by
    apply (density_cont H.free (Split.regular p k q y false)).mono
    rintro _ ⟨x,_,rfl⟩
    exact time_lt H.pos x
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_deriv_smul_comp' d c j,
    ← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => elem p H q y x
end MWZ.Incline
