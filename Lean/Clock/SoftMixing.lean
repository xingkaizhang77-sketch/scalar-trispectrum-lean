module
public import Clock.Continue
/-! B.1 → B.3 with the late-time coefficients (3.9) at the open end.
The normalized radial moments give the Mellin integral
of (1+u)exp(-u)K_{iμ}(u) and the two factors −exp(±πλ/2)/(2√π).
SoftTime proves the reduction with z=ε∓i on the original time axis. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD
def S : ℂ := ↑(Real.sqrt Real.pi)
def T : ℂ := ↑(Real.sqrt 2)
def a (l : ℝ) := -(3/2:ℂ)-ix l
def R (l m : ℝ) := Gamma (1/2-ix (l+m))*Gamma (1/2-ix (l-m)) /
    (Γden l m)
where Γden (l m : ℝ) := Δ (l+m)*Δ (l-m)

def g (l m y : ℝ) : ℂ := -I*(2:ℂ)^ix (l-y)*Gamma (-ix y)/(T*S*Gamma (-ix l))*
  Complex.cosh (InIn.angle (l-y))*R l m
def late (y : ℝ) := Complex.exp ((Real.pi:ℂ)*y/2-I*Real.pi/4) *
  Gamma (-ix y)*(2:ℂ)^(-ix y)/(2*S)
def ray (l m : ℝ) (sign : ℂ) :=
  -(Complex.exp (sign*Real.pi*l/2)/(2*S))*cont (a l) m
def mix (l m y : ℝ) := conj (late (-y))*ray l m 1 - late y*ray l m (-1)

lemma den_eq (l m : ℝ) : denom (a l) m = Δ (l+m)*Δ (l-m) := by
  rw [fact]
  unfold a Δ ix
  push_cast
  ring
lemma valid (l m : ℝ) : DifferentiableAt ℂ (fun z => cont z m) (a l) := by
  apply holomorphic (by norm_num [a,ix])
  rw [den_eq]
  exact mul_ne_zero (delta_ne _) (delta_ne _)

lemma S2 : S^2 = (Real.pi:ℂ) := by
  unfold S
  rw [← ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
lemma T2 : T^2 = 2 := by
  unfold T
  rw [← ofReal_pow,Real.sq_sqrt (by norm_num),ofReal_ofNat]
lemma Sn : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
lemma Tn : T ≠ 0 := ofReal_ne_zero.mpr (by positivity)
lemma basePhase (l : ℝ) : (2:ℂ)^(a l+2) = T/((2:ℂ)^ix l) := by
  rw [show a l+2=1/2-ix l by unfold a;ring,cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0)]
  unfold T
  rw [Real.sqrt_eq_rpow,ofReal_cpow (by norm_num)]
  push_cast
  rfl
lemma continued (l m : ℝ) (hl : 0 < l) :
    cont (a l) m = T*S*(2:ℂ)^ix l / Gamma (-ix l)*R l m := by
  have h : -ix l ≠ 0 := by
    intro e;have := congrArg im e;simp [ix,hl.ne'] at this
  have p : (2:ℂ)^ix l ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [cont,mellin (by norm_num [a,ix] : 0 < (a l+2).re),den_eq,basePhase,
    show a l+2+ix m = 1/2-ix (l-m) by unfold a ix;push_cast;ring,
    show a l+2-ix m = 1/2-ix (l+m) by unfold a ix;push_cast;ring,
    show a l+2+1/2 = -ix l+1 by unfold a;ring, Gamma_add_one _ h,
    show 2*a l+3=2*(-ix l) by unfold a;ring]
  unfold R R.Γden
  change 2*(-ix l)*(S*_ * _ / _) / _ = _
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have t := Tn
  generalize -ix l = z at h ⊢
  generalize (2:ℂ)^ix l = v at p ⊢
  field_simp
  ring_nf
  simp [T2]

lemma phases (l y : ℝ) :
    Complex.exp (-((Real.pi:ℂ)*y/2)+I*Real.pi/4)*Complex.exp (1*Real.pi*l/2) -
    Complex.exp ((Real.pi:ℂ)*y/2-I*Real.pi/4)*Complex.exp (-1*Real.pi*l/2) =
      2*I*Complex.cosh (InIn.angle (l-y)) := by
  let z := InIn.angle (l-y)
  rw [← Complex.exp_add,← Complex.exp_add,
    show -((Real.pi:ℂ)*y/2)+I*Real.pi/4+1*Real.pi*l/2 = Real.pi/2*I+z by
      unfold z InIn.angle;push_cast;ring,
    show (Real.pi:ℂ)*y/2-I*Real.pi/4+-1*Real.pi*l/2 = -(Real.pi/2*I)+ -z by
      unfold z InIn.angle;push_cast;ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg ((Real.pi:ℂ)/2*I),
    Complex.exp_pi_div_two_mul_I,inv_I,Complex.cosh]
  unfold z
  ring
lemma bar (y : ℝ) : conj (late (-y)) =
    Complex.exp (-((Real.pi:ℂ)*y/2)+I*Real.pi/4)*Gamma (-ix y)*(2:ℂ)^(-ix y)/(2*S) := by
  have e : (2:ℂ).arg ≠ Real.pi := by
    rw [← ofReal_ofNat, arg_ofReal_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.pi_pos.ne
  have he := Complex.conj_cpow 2 (conj (-ix (-y))) e
  simp only [starRingEnd_self_apply] at he
  unfold late S
  rw [map_div₀,map_mul,map_mul,← Complex.exp_conj,← Gamma_conj,← he]
  simp [ix,map_ofNat,sub_eq_add_neg]
  ring_nf
lemma mix_eq (l m y : ℝ) (hl : 0 < l) : mix l m y = g l m y := by
  rw [mix,bar,ray,ray,continued l m hl,g,late,
    show ix (l-y)=ix l+ -ix y by simp [ix];ring,cpow_add _ _ (by norm_num : (2:ℂ)≠0)]
  have e := phases l y
  generalize Complex.cosh (InIn.angle (l-y)) = C at e ⊢
  generalize Complex.exp (-((Real.pi:ℂ)*y/2)+I*Real.pi/4) = A at e ⊢
  generalize Complex.exp (1*Real.pi*l/2) = B at e ⊢
  generalize Complex.exp ((Real.pi:ℂ)*y/2-I*Real.pi/4) = D at e ⊢
  generalize Complex.exp (-1*Real.pi*l/2) = F at e ⊢
  have hn := Sn
  have ht := Tn
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
  rw [T2]
  linear_combination -2*Gamma (-ix y)*R l m / Gamma (-ix l)*e
end Clock.BD
