module
public import MWZ.CommonSourcePair
/-! The soft-source SK difference starts at the third power.  Its
coefficient has no residual negative powers of the momentum modulus. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.FiniteCollapsed Clock.Bulk.SoftRetarded

private lemma shifted {w : ℂ} (h : ‖w‖ ≤ 1) :
    ‖(1-w)*exp w - (1-w^2/2-w^3/3)‖ ≤ 3*‖w‖^4 := by
  have t := Complex.exp_bound h (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  have t' : ‖exp w - (1+w+w^2/2+w^3/6)‖ ≤ ‖w‖^4 := by
    apply t.trans
    nlinarith [pow_nonneg (norm_nonneg w) 4]
  have s : ‖1-w‖ ≤ 2 := by
    have a := norm_sub_le (1:ℂ) w
    rw [norm_one] at a
    linarith
  rw [show (1-w)*exp w - (1-w^2/2-w^3/3) =
    (1-w)*(exp w - (1+w+w^2/2+w^3/6)) - w^4/6 by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_div,norm_pow]
  norm_num
  have m := mul_le_mul s t' (norm_nonneg _) (by norm_num)
  nlinarith [pow_nonneg (norm_nonneg w) 4]

private def src (B w : ℂ) := (I*(1-w)+B*w^2)*exp w
private def approx (B w : ℂ) := I*(1-w^2/2-w^3/3)+B*(w^2+w^3)

private lemma src_err (B : ℂ) {w : ℂ} (h : ‖w‖ ≤ 1) :
    ‖src B w - approx B w‖ ≤ (3+‖B‖)*‖w‖^4 := by
  rw [show src B w - approx B w =
      I*((1-w)*exp w-(1-w^2/2-w^3/3))+B*w^2*(exp w-1-w) by unfold src approx;ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul,norm_mul,norm_mul,norm_pow]
  apply (add_le_add (shifted h)
    (mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le h) (by positivity))).trans
  exact le_of_eq (by ring)

private lemma src_bound (B : ℂ) {w : ℂ} (h : ‖w‖ ≤ 1) :
    ‖src B w - src B (-w) - 2*(B-I/3)*w^3‖ ≤ 2*(3+‖B‖)*‖w‖^4 := by
  have e := src_err B (w:=-w) (by rwa [norm_neg])
  rw [norm_neg] at e
  rw [show src B w - src B (-w) - 2*(B-I/3)*w^3 =
      (src B w - approx B w)-(src B (-w)-approx B (-w)) by unfold approx;ring]
  exact (norm_sub_le _ _).trans <| (add_le_add (src_err B h) e).trans (le_of_eq (by ring))

def sourceB (p : Model) := -2*(1-(p.c:ℂ))*p.l*χ 1 p.l p.m

private lemma exact_src (p : Model) (k t : ℝ) :
    delta p k t = Bulk.power (ix (-p.l)) t * extNorm k *
      (src (sourceB p) (I*k*t) - src (sourceB p) (-(I*k*t))) := by
  simp only [delta,External.both,SoftRetarded.total,SoftRetarded.source,vel,Bulk.external,light,plane,
    Dyson.branchSign,Bool.false_eq_true,ite_true,ite_false,src,sourceB,
    show -I*↑k*(-1)*↑t = I*↑k*↑t by ring,
    show -I*↑k*1*↑t = -(I*↑k*↑t) by ring,neg_sq,mul_pow,I_sq]
  ring

private lemma exact_coeff (p : Model) {k : ℝ} (hk : 0<k) (t : ℝ) :
    extNorm k * (2*(sourceB p-I/3)*(I*k*t)^3) = C p * (t:ℂ)^3 := by
  have e : (I:ℂ)^3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
  rw [mul_pow,mul_pow,e]
  unfold C sourceB extNorm
  have n := ofReal_ne_zero.mpr hk.ne'
  field_simp
  ring_nf
  simp [I_sq,sub_eq_add_neg]

lemma delta_estimate (p : Model) {k t : ℝ} (hk : 0<k) (ht : t<0) (h : k*(-t) ≤ 1) :
    ‖delta p k t - C p * Bulk.power (ix (-p.l)) t * (t:ℂ)^3‖ ≤
    (3+‖sourceB p‖) * k * (-t)^4 := by
  have nw : ‖I*(k:ℂ)*t‖ = k*(-t) := by
    rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hk.le,Real.norm_of_nonpos ht.le]
  have u := src_bound (sourceB p) (w:=I*k*t) (by rwa [nw])
  rw [nw] at u
  have ph : ‖Bulk.power (ix (-p.l)) t‖ = 1 := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
    simp [ix]
  rw [exact_src,mul_comm (C p),mul_assoc _ (C p),←exact_coeff p hk t,←mul_assoc,←mul_sub,
    norm_mul, norm_mul,ph,one_mul]
  apply (mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans
  rw [extNorm,norm_div,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hk.le]
  norm_num
  exact le_of_eq (by field_simp)
end MWZ.CommonBC
