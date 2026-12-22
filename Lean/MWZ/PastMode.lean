module
public import MWZ.PastPair
public import Clock.BDModeTallBase
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK.Initial
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
open Clock.Bulk.SK.Initial.Tall Clock.BD.Schlafli
variable {r m : ℝ}

def core (r : ℝ) (u : Wave) (t : ℝ) := exp (-I*r*t)*H u t

lemma pos_bound (V : Vacuum r m) : Tall.bounded (core r V.u) := by
  have hr := V.pos
  have d : (1:ℝ)^2 = 1 := one_pow _
  have h : (-1:ℝ)^2 = 1 := by norm_num
  obtain ⟨A,ha,a⟩ := demod_b V.free V.posData hr d
  obtain ⟨B,hb,b⟩ := demod_b V.free V.posData hr h
  obtain ⟨C,hc,c⟩ := demod_s V.free V.posData hr d
  have z : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  refine ⟨A+B+2*r*C,by positivity,fun _ _ t ht => ?_⟩
  have i := H_deriv V.free (zero_lt_one.trans_le ht)
  have w := (((dreal t).const_mul (-I*r)).cexp.mul i)
  have g (s : ℝ) : ‖demod r s V.u V.du t‖ = ‖Clock.Bulk.SK.Initial.D r s V.u V.du t‖ := by
    simp [demod,norm_exp]
  refine ⟨?_,w.differentiableAt,?_⟩
  · have j : H V.u t = Clock.Bulk.SK.Initial.D r 1 V.u V.du t + Clock.Bulk.SK.Initial.D r (-1) V.u V.du t := by
      simp only [Clock.Bulk.SK.Initial.D,ofReal_neg,ofReal_one]
      ring
    have e := (a 0 z t ht).1
    have f := (b 0 z t ht).1
    rw [g] at e f
    simp only [core,norm_mul,norm_exp,mul_re,neg_re,I_re,neg_zero,ofReal_im,mul_zero,sub_zero,
      zero_mul,Real.exp_zero,one_mul]
    rw [j]
    exact (norm_add_le _ _).trans ((add_le_add e f).trans (le_add_of_nonneg_right (by positivity)))
  · change ‖deriv (core r V.u) t‖ ≤ _
    have k : deriv (core r V.u) t =
        (-2*I*r)*exp (-I*r*t)*Clock.Bulk.SK.Initial.D r 1 V.u V.du t := by
      apply w.deriv.trans
      have t1 := ofReal_ne_zero.mpr hr.ne'
      simp only [Clock.Bulk.SK.Initial.D,ofReal_one]
      field_simp
      ring
    have e := c 0 z t ht
    rw [g] at e
    rw [k,norm_mul,norm_mul,norm_exp]
    simp only [mul_re,neg_re,I_re,neg_zero,ofReal_im,mul_zero,sub_zero,zero_mul,
      Real.exp_zero,mul_one,norm_mul,norm_neg,Complex.norm_ofNat,norm_I,norm_real,
      Real.norm_of_nonneg hr.le]
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*r)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

def slowMode (a : Bool) (r m t : ℝ) :=
  if a then conj (core r (mode r m) t) else core r (mode r m) t
lemma slow_bound (hr : 0<r) (hm : 0<m) (a : Bool) : Tall.bounded (slowMode a r m) := by
  have j : Tall.bounded (core r (mode r m)) := pos_bound (vacuum hr hm.ne')
  cases a
  · exact j
  obtain ⟨A,h,b⟩ := j
  refine ⟨A,h,fun x hx t ht => ?_⟩
  obtain ⟨i,u,v⟩ := b x hx t ht
  have y := u.hasDerivAt.star
  refine ⟨?_,y.differentiableAt,?_⟩
  · simpa only [slowMode,ite_true,norm_conj] using i
  · change ‖deriv (fun t => star (core r (mode r m) t)) t‖ ≤ _
    rw [y.deriv,norm_star]
    exact v
end MWZ.Past
