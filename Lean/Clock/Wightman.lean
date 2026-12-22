module
public import Clock.Moduli
/-! Use the same two coefficients of (3.9) in all three observables.
In D_< the first mode is conjugated. In D_> the two diagonal entries
are interchanged. The two off-diagonal entries are the same in both. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

def thermal (m : ℝ) := 1/(2*m*(1-decay m^2))
def relativePhase (m : ℝ) := (2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))

lemma pow_unit (x : ℝ) : normSq ((2:ℂ)^(-ix x)) = 1 := by
    rw [normSq_eq_norm_sq, ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2)]
    simp [ix]
lemma exp_norm (x : ℝ) : normSq (Complex.exp ((Real.pi:ℂ)*x/2-I*Real.pi/4)) = Real.exp (Real.pi*x) := by
    rw [normSq_eq_norm_sq,norm_exp,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring

lemma late_norm (m : ℝ) (hm : 0 < m) : normSq (late m) = thermal m := by
  have hs : normSq S = Real.pi := by rw [S,normSq_ofReal,← sq,Real.sq_sqrt Real.pi_pos.le]
  unfold late thermal
  rw [normSq_div,normSq_mul,normSq_mul,exp_norm,imag_gamma m hm,pow_unit,normSq_mul,hs,normSq_ofNat,sh_scaled]
  field_simp [Real.pi_ne_zero]

lemma late_ratio (m : ℝ) (hm : 0 < m) :
    late m = late (-m) * (↑(Real.exp (Real.pi*m))*relativePhase m) := by
  have hg : Gamma (ix m) ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have := congrArg im he
    simp [ix,hm.ne'] at this
  have a : ix (-m) = -ix m := by simp [ix]
  have b : (2:ℂ)^ix m * (2:ℂ)^(-2*ix m) = (2:ℂ)^(-ix m) := by
    rw [← cpow_add _ _ (by norm_num)];congr 1;ring
  have c : Complex.exp ((Real.pi:ℂ)*(-m:ℝ)/2-I*Real.pi/4)*↑(Real.exp (Real.pi*m)) =
      Complex.exp ((Real.pi:ℂ)*m/2-I*Real.pi/4) := by
    rw [ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
  rw [late,late,relativePhase,a,neg_neg,← c,← b]
  field_simp

lemma late_low (m : ℝ) :
    normSq (late (-m)) = decay m^2*normSq (late m) := by
  simp only [late,normSq_div,normSq_mul,pow_unit,exp_norm]
  rw [show -ix (-m) = conj (-ix m) by simp [ix],Gamma_conj,normSq_conj,
    mul_neg,decay,Real.exp_neg]
  field_simp

lemma coherence (m : ℝ) (hm : 0 < m) :
    conj (late (-m))*late m = ↑(decay m*thermal m)*relativePhase m := by
  conv_lhs => rhs; rw [late_ratio m hm]
  rw [← mul_assoc,mul_comm (conj _),mul_conj,late_low,late_norm m hm,
    ofReal_mul,ofReal_pow,ofReal_mul]
  have e : (decay m:ℂ)*↑(Real.exp (Real.pi*m))=1 := by
    rw [← ofReal_mul,decay,← Real.exp_add,neg_add_cancel,Real.exp_zero,ofReal_one]
  linear_combination (decay m:ℂ)*thermal m*relativePhase m*e

open InIn
/-- The momentum phases L=|ln R| and X are external. Coefficients are
products of the same mode used for the external soft leg. -/
def exchangeEnds (p q : End) (l m L : ℝ) (X : ℂ) : Reg := fun ε r =>
  let a := normSq (late m)
  let b := normSq (late (-m))
  let z := conj (late (-m))*late m*X
  let C := fun P Q u v => inin P Q (Real.exp L) u v ε r
  let T := cis ((l-m)*L)*C p p a b +
    cis ((l+m)*L)*C q q b a +
    (cis (l*L)*z)*C q p 1 1 +
    (cis (l*L)*conj z)*C p q 1 1
  T + conj T

/-- The reduced form used after evaluating the two hard endpoints. -/
def exchangeSK (α d l m L : ℝ) (X : ℂ) : Reg :=
  exchangeEnds (line α d l m (-m)) (line α d l m m) l m L X

lemma exchangeSK_eval (α d l m L : ℝ) (X : ℂ) (ha : α ≠ 0) (hm : 0 < m) :
    Evaluates (exchangeSK α d l m L X)
      ((thermal m:ℂ)*↑(clockSum l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m)))) := by
  apply ((contour_eval α d l m L X ha).scale (thermal m)).congr
  intro ε r hr hs
  have scale (p q : End) (k a b : ℝ) :
      channel p q (k*a) (k*b) ε r = k*channel p q a b ε r := by
    unfold channel
    push_cast
    ring
  have lo (p : End) : channel p p (thermal m) (decay m^2*thermal m) ε r =
      thermal m*channel p p 1 (decay m^2) ε r := by
    simpa [mul_comm (decay m^2) (thermal m)] using scale p p (thermal m) 1 (decay m^2)
  have hi (p : End) : channel p p (decay m^2*thermal m) (thermal m) ε r =
      thermal m*channel p p (decay m^2) 1 ε r := by
    simpa [mul_comm (decay m^2) (thermal m)] using scale p p (thermal m) (decay m^2) 1
  have cross (p q : End) : channel p q (decay m) (decay m) ε r =
      decay m*channel p q 1 1 ε r := by simpa using scale p q (decay m) 1 1
  simp only [exchangeSK,exchangeEnds,fromContour,inin_eq _ _ _ _ _ _ _ hr hs,late_low,late_norm m hm,
    coherence m hm,relativePhase,lo,hi,cross,ofReal_mul,map_add,map_mul,conj_ofReal]
  ring

/-- Select the difference-frequency channel before integration. At
unit external phase the two orientations pick out the cosine coefficient.
Units are those of (3.32) before its dimensionless coupling factor. -/
def difference (α d l m : ℝ) : Reg := fun ε r =>
  let p := line α d l m (-m)
  let T := inin p p 1 (normSq (late m)) (normSq (late (-m))) ε r
  ↑(8*m/Real.pi)*(T+conj T)

lemma difference_eval (α d l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) :
    Evaluates (difference α d l m) (↑(cosineCoeff d l m):ℂ) := by
  let p := line α d l m (-m)
  have he : Evaluates (inin p p 1 (normSq (late m)) (normSq (late (-m))))
      ((thermal m:ℂ)*InIn.coeff l m*↑(normSq (V d (ix l) (Δ (-m))*J (l-m)))) := by
    have h := (channel_eval p p 1 (decay m^2)).scale (thermal m)
    rw [show p.w = l-m by simp [p,line,sub_eq_add_neg],(weight_eq l m).1,
      show p.coeff = _ from line_coeff α d l m (-m) ha (neg_sq m),← sub_eq_add_neg,
      mul_conj,← mul_assoc] at h
    apply h.congr
    intro ε r hr hs
    rw [inin_eq _ _ _ _ _ _ _ hr hs,late_low,late_norm m hm]
    unfold channel
    push_cast
    ring
  have u := (he.add he.bar).scale (↑(8*m/Real.pi))
  convert u using 1
  · rfl
  · simp only [InIn.coeff,map_add,map_mul,conj_I,conj_ofReal,cosineCoeff,thermal]
    push_cast
    have hn := ofReal_ne_zero.mpr hm.ne'
    simp only [div_eq_mul_inv,mul_inv]
    field_simp
    ring
end Clock.BD
