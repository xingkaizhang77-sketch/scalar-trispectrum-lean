module
public import MWZ.CommonSourceTail
/-! At the shared late surface the two SK signs cancel all terms with
unequal exponents. The remaining factor is independent of the momentum and
of the common surface. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000

def coef (p : Model) (k : ℝ) (a : Bool) (N : ℂ) (u : Bool) :=
  -MWZ.sign a*N*(if a then I else 1)*Split.amp k p.m (!a) u / z p (!u)
def mainOuter (p : Model) (k : ℝ) (a : Bool) (N : ℂ) (b : ℝ) :=
  ∑ u : Bool, coef p k a N u * Bulk.power (-z p (!u)) b

def residueOuter (p : Model) : ℂ :=
  I * C p / (2*p.m) * (1/(z p true)^2 - 1/(z p false)^2)

private lemma determinant (k m : ℝ) (hm : 0<m) :
    Split.amp k m true true*Split.amp k m false false -
    Split.amp k m true false*Split.amp k m false true = 1/(2*(m:ℂ)) := by
  have h := paired_amp k m true true
  have g := paired_amp k m true false
  simp only [index,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at h g
  rw [h,g,BD.late_low,BD.late_norm m hm,BD.thermal]
  have hd : 0 < 1 - decay m ^ 2 := by
    have j : decay m < 1 := by
      rw [decay,Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (mul_pos Real.pi_pos hm)
    have u : 0 < decay m := Real.exp_pos _
    nlinarith
  have r : 1/(2*m*(1-decay m ^ 2)) -
      decay m^2*(1/(2*m*(1-decay m ^ 2)))=1/(2*m) := by
    field_simp
  exact_mod_cast r

private lemma product_id (A B D E X Y U V r s N J : ℂ) :
    ((-1*N*I*D/s)*U + (-1*N*I*E/r)*V) *
        (-(1*A*J/r)*X + -(1*B*J/s)*Y) +
    ((-(-1)*N*1*A/s)*U + (-(-1)*N*1*B/r)*V) *
        (-(I*D*J/r)*X + -(I*E*J/s)*Y) =
      N * I * J * (A*E - B*D) * ((V*X)/r^2 - (U*Y)/s^2) := by ring

theorem product (p : Model) (k : ℝ) (N : ℂ) {b : ℝ} (hb : b<0) :
    ∑ a : Bool, mainOuter p k a N b * mainTail p k a b = N * residueOuter p := by
  have u (a : Bool) : Bulk.power (-z p a) b * Bulk.power (z p a) b = 1 := by
    rw [Bulk.power,Bulk.power,←cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr hb).ne'),
      neg_add_cancel,cpow_zero]
  simp only [Fintype.sum_bool,mainOuter,mainTail,coef,MWZ.sign,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  rw [product_id,u,u,determinant k p.m (Action.mu_pos p.principal),residueOuter]
  ring
end MWZ.CommonOuter
