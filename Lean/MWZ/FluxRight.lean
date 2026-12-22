module
public import MWZ.FluxWeights
/-! Evaluate the other end of the local product. The nonvanishing
statement uses the range of c in the paper's mass plots. -/
open Complex Clock Clock.Bulk Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
variable (p : Model) {v : ℝ} {j : Vec}

lemma v_ne (hz : 0 < p.c) (hc : p.c < 1) (v : ℝ) :
    Clock.V (↑(1-p.c:ℝ)) (ix p.l) (Δ v) ≠ 0 := by
  have z : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have w : Δ v - ix p.l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have u : 1 - ↑(1-p.c:ℝ) ≠ (0:ℂ) := by simp [hz.ne']
  apply mul_ne_zero u
  intro h
  have a := (eq_div_iff (mul_ne_zero z w)).mp (sub_eq_zero.mp h)
  have b := congrArg Complex.im a
  have d := congrArg Complex.re a
  norm_num [Δ,ix,mul_pow,I_sq,← ofReal_pow] at b d
  have e : p.l = 2*v := by linarith
  rw [e] at d
  nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg v),sq_nonneg v]

lemma j_ne (w : ℝ) : Clock.J w ≠ 0 := by
  have h : 0 < normSq (Clock.J w) := by
    rw [modulus]
    have := Real.cosh_pos (Real.pi*w)
    positivity
  exact fun e => h.ne' (by rw [e];simp)

lemma y_eq (j : Vec) (v : ℝ) :
    sumAt v (out p j true) = I * size (mag j) (p.l+v) *
      (2 * Complex.sinh (InIn.angle (p.l+v))) * (Split.endpoint p true v).coeff := by
  have w : (Split.endpoint p true v).w = p.l+v := rfl
  simp only [sumAt,out,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,
    InIn.plusAns,InIn.minusAns,w,Complex.sinh]
  ring

lemma y_ne (hj : 0 < mag j) (ha : p.α ≠ 0) (hz : 0 < p.c) (hc : p.c < 1)
    (hv : v^2=p.m^2) : sumAt v (out p j true) ≠ 0 := by
  rw [y_eq,Ray.bulk_coeff p ha hv]
  have t : Complex.sinh (InIn.angle (p.l+v)) ≠ 0 := by
    have h := (BD.hyper (p.l+v)).2
    intro e
    rw [e,map_zero] at h
    linarith [BD.ch_pos (p.l+v)]
  have r := ofReal_ne_zero.mpr hj.ne'
  have s : size (mag j) (p.l+v) ≠ 0 := mul_ne_zero (by simp [extNorm,r])
    (cpow_ne_zero_iff.mpr (.inl (mul_ne_zero two_ne_zero r)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero s) (mul_ne_zero two_ne_zero t))
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr
      (div_ne_zero ha (pow_ne_zero 2 p.scale_pos.ne')))) (v_ne p hz hc v)) (j_ne _))

variable (u : Bool) {i : Vec}
def amplitude (p : Model) (i j : Vec) (u : Bool) :=
  one p.m u (residue p (mag i) false) (out p j true)

theorem survives (hi : 0 < mag i) (hj : 0 < mag j) (hl : 0 < p.l) (ha : p.α ≠ 0)
    (hz : 0 < p.c) (hc : p.c < 1) : amplitude p i j u ≠ 0 :=
  join_ne u p false hi hl ha hz.ne' hc.ne _ (y_ne p hj ha hz hc (by rw [neg_sq,index_sq]))
end MWZ.Flux
