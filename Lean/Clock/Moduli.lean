module
public import Clock.SoftMixing
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD
def sh (x : ℝ) := Real.sinh (Real.pi*x)
def ch (x : ℝ) := Real.cosh (Real.pi*x)
def D (x : ℝ) := x^2+9/4
lemma sh_pos {x : ℝ} (hx : 0 < x) : 0 < sh x := by
  rw [sh,Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_self (mul_pos Real.pi_pos hx)))) two_pos
lemma ch_pos (x : ℝ) : 0 < ch x := Real.cosh_pos _
lemma D_pos (x : ℝ) : 0 < D x := by unfold D;positivity

lemma imag_gamma (x : ℝ) (hx : 0 < x) :
    normSq (Gamma (-ix x)) = Real.pi/(x*sh x) := by
  have hn : -ix x ≠ 0 := by
    intro h;have := congrArg im h;simp [ix,hx.ne'] at this
  have h := Gamma_mul_Gamma_one_sub (ix x)
  rw [show 1-ix x = -ix x+1 by ring,Gamma_add_one _ hn,
    show (Real.pi:ℂ)*ix x = ↑(Real.pi*x)*I by simp [ix,mul_assoc],
    Complex.sin_mul_I,← ofReal_sinh] at h
  have e : -ix x = conj (ix x) := by simp [ix]
  rw [e,Gamma_conj,normSq_conj]
  apply ofReal_injective
  rw [← mul_conj,← Gamma_conj,← e,ofReal_div,ofReal_mul]
  apply mul_left_cancel₀ hn
  rw [show -ix x * (Gamma (ix x) * Gamma (-ix x)) = Gamma (ix x)*(-ix x*Gamma (-ix x)) by ring,h]
  unfold ix sh
  simp only [div_eq_mul_inv,mul_inv,inv_I]
  field_simp [ofReal_ne_zero.mpr hx.ne']
lemma hyper (x : ℝ) : normSq (Complex.cosh (InIn.angle x)) = ch x/2 ∧
    normSq (Complex.sinh (InIn.angle x)) = ch x/2 := by
  let z := InIn.angle x
  have e : z+conj z = ↑(Real.pi*x) := by simp [z,InIn.angle,map_ofNat];ring
  have f : z-conj z = -(Real.pi/2*I) := by simp [z,InIn.angle,map_ofNat];ring
  have p := Complex.cosh_add z (conj z)
  have q := Complex.cosh_sub z (conj z)
  rw [e,← ofReal_cosh] at p
  rw [f,Complex.cosh_neg,Complex.cosh_mul_I,Complex.cos_pi_div_two] at q
  unfold ch
  constructor <;> apply ofReal_injective <;>
    rw [← mul_conj,ofReal_div,ofReal_ofNat]
  · rw [← Complex.cosh_conj];unfold z at p q;linear_combination -p/2 - q/2
  · rw [← Complex.sinh_conj];unfold z at p q;linear_combination -p/2 + q/2

lemma half (x : ℝ) : normSq (Gamma (1/2-ix x)) = Real.pi/ch x := by
  have h := half_norm (-x)
  simpa [ch,ix,sub_eq_add_neg] using h
lemma sqΔ (x : ℝ) : normSq (Δ x) = D x := by
  norm_num [Δ,D,normSq_apply,ix]
  ring
lemma mod_g (l m y : ℝ) (hl : 0 < l) (hm : 0 < m) (hy : y=m ∨ y= -m) :
    normSq (g l m y) = Real.pi*l*sh l/(4*m*sh m*ch (l+y)*D (l+m)*D (l-m)) := by
  have h : normSq (Gamma (-ix y)) = Real.pi/(m*sh m) := by
    rcases hy with rfl|rfl
    · exact imag_gamma _ hm
    · rw [show -ix (-m) = conj (-ix m) by simp [ix],Gamma_conj,normSq_conj,imag_gamma _ hm]
  have hp : normSq ((2:ℂ)^ix (l-y)) = 1 := by
    rw [normSq_eq_norm_sq, ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2)]
    simp [ix]
  have ht : normSq T = 2 := by
    rw [T,normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]
  have hs : normSq S = Real.pi := by
    rw [S,normSq_ofReal,← sq,Real.sq_sqrt Real.pi_pos.le]
  unfold g R R.Γden
  simp only [normSq_mul,normSq_div,normSq_neg,normSq_I,h,hp,ht,hs,imag_gamma l hl,half,sqΔ,
    (hyper _).1]
  rcases hy with rfl|rfl
  all_goals simp only [sub_neg_eq_add,← sub_eq_add_neg,one_mul]
  all_goals field_simp [(ch_pos _).ne',Real.pi_ne_zero]; ring

lemma mod_Q (w : ℝ) (r t u : ℂ) :
    normSq (Q w r t u) = 2*Real.pi*normSq (InIn.shapeTerm w r t u) := by
  change normSq (2 * Complex.sinh (InIn.angle w) * _ * InIn.shapeTerm w r t u) = _
  simp only [normSq_mul,normSq_ofNat,(hyper w).2,half_norm,ch]
  field_simp [(Real.cosh_pos _).ne']
lemma mod_sk (w : ℝ) : normSq (sk w*J w) = Real.pi/8*ratio w := by
  unfold sk ratio
  have h := (hyper w).2
  unfold InIn.angle at h
  rw [normSq_mul,normSq_mul,normSq_mul,normSq_neg,normSq_ofNat,normSq_I,h,modulus,ch]
  field_simp [(Real.cosh_pos _).ne']
  norm_num
lemma sh_scaled (x : ℝ) : sh x = Real.exp (Real.pi*x)/2*(1-decay x^2) := by
  unfold sh decay
  rw [Real.sinh_eq,Real.exp_neg]
  field_simp
lemma ch_scaled (x : ℝ) : ch x = Real.exp (Real.pi*x)/2*(1+decay x^2) := by
  unfold ch decay
  rw [Real.cosh_eq,Real.exp_neg]
  field_simp

lemma quotient (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    normSq (g l m m / g l m (-m)) = ch (l-m)/ch (l+m) ∧
    ch (l-m)/ch (l+m)/decay m^2 = (1+decay (l-m)^2)/(1+decay (l+m)^2) := by
  constructor
  · rw [normSq_div,mod_g _ _ _ hl hm (.inl rfl),mod_g _ _ _ hl hm (.inr rfl),← sub_eq_add_neg]
    field_simp [Real.pi_ne_zero, (sh_pos hl).ne', (sh_pos hm).ne', (ch_pos _).ne', (D_pos _).ne']
  · rw [ch_scaled,ch_scaled,show Real.exp (Real.pi*(l-m)) =
        Real.exp (Real.pi*(l+m))*decay m^2 by
          unfold decay;rw [← Real.exp_nat_mul,← Real.exp_add];push_cast;congr 1;ring]
    field_simp [show decay m ≠ 0 from (Real.exp_pos _).ne']

lemma minus_scaled (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    normSq (g l m (-m)) = Real.pi*l/(2*m)*(1-decay l^2)/
    ((1-decay m^2)*(1+decay (l-m)^2)*D (l+m)*D (l-m)) := by
  rw [mod_g _ _ _ hl hm (.inr rfl),← sub_eq_add_neg,sh_scaled,sh_scaled,ch_scaled,
    show Real.exp (Real.pi*l) = Real.exp (Real.pi*m)*Real.exp (Real.pi*(l-m)) by
      rw [← Real.exp_add];congr 1;ring]
  field_simp
  ring
end Clock.BD
