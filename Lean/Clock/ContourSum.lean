module
public import Clock.Exchange

/-! Wightman weights a,b for D_< and D_>. For R≥1 the clock part
of ++ uses D_< and -- uses D_>. No integrated SK weights are inputs. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def channel (p q : End) (a b : ℝ) : Reg := fun e r =>
  a*rect p q I I e r + b*rect p q (-I) (-I) e r +
  (-a:ℂ)*rect p q I (-I) e r + (-b:ℂ)*rect p q (-I) I e r

def growth (w : ℝ) := Real.exp (Real.pi*w)
def weight (x y a b : ℝ) : ℂ :=
  ↑(a*growth ((x+y)/2)+b*decay ((x+y)/2)) +
  I*↑(a*growth ((x-y)/2)-b*decay ((x-y)/2))

lemma exps (x y : ℝ) :
    Complex.exp (angle x)*conj (Complex.exp (angle y)) = ↑(growth ((x+y)/2)) ∧
    Complex.exp (-angle x)*conj (Complex.exp (-angle y)) = ↑(decay ((x+y)/2)) ∧
    Complex.exp (angle x)*conj (Complex.exp (-angle y)) = -I*↑(growth ((x-y)/2)) ∧
    Complex.exp (-angle x)*conj (Complex.exp (angle y)) = I*↑(decay ((x-y)/2)) := by
  have e : Complex.exp (-(↑Real.pi/2*I)) = -I := by
    rw [Complex.exp_neg,Complex.exp_pi_div_two_mul_I,inv_I]
  simp only [angle,← Complex.exp_conj,map_neg,map_div₀,map_sub,map_mul,conj_ofReal,conj_I,
    map_ofNat,growth,decay,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_add,ofReal_sub,ofReal_div,ofReal_ofNat]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [← Complex.exp_add]; congr 1; ring
  · conv_rhs => rw [← e]
    rw [← Complex.exp_add,← Complex.exp_add]; congr 1; ring
  · conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add,← Complex.exp_add]; congr 1; ring

lemma channel_eval (p q : End) (a b : ℝ) :
    Evaluates (channel p q a b) (weight p.w q.w a b * (p.coeff * conj q.coeff)) := by
  have v := ((((integrate p q I I (.inl rfl) (.inl rfl)).scale a).add
    ((integrate p q (-I) (-I) (.inr rfl) (.inr rfl)).scale b)).add
    ((integrate p q I (-I) (.inl rfl) (.inr rfl)).scale (-a:ℂ))).add
    ((integrate p q (-I) I (.inr rfl) (.inl rfl)).scale (-b:ℂ))
  convert v using 1 <;> try rfl
  obtain ⟨e,f,g,h⟩ := exps p.w q.w
  simp only [weight,ofReal_add,ofReal_mul,ofReal_sub,plusAns,minusAns,map_mul]
  linear_combination -a*p.coeff*conj q.coeff*e - b*p.coeff*conj q.coeff*f +
    a*p.coeff*conj q.coeff*g + b*p.coeff*conj q.coeff*h

def coeff (l m : ℝ) : ℂ := (E l m:ℂ)+I*↑(1-decay m^2 : ℝ)
lemma weight_eq (l m : ℝ) :
    weight (l-m) (l-m) 1 (decay m^2) = coeff l m ∧
    weight (l+m) (l+m) (decay m^2) 1 = conj (coeff l m) ∧
    weight (l+m) (l-m) (decay m) (decay m) = coeff l m ∧
    weight (l-m) (l+m) (decay m) (decay m) = conj (coeff l m) := by
  have f (x y : ℝ) : decay x * decay y = decay (x+y) := by
    unfold decay;rw [← Real.exp_add];congr 1;ring
  have g (x y : ℝ) : decay x * growth y = growth (y-x) := by
    unfold decay growth;rw [← Real.exp_add];congr 1;ring
  have f₁ : decay m^2*decay (l-m) = decay (l+m) := by
    rw [pow_two,f,f];congr 1;ring
  have g₁ : decay m^2*growth (l+m) = growth (l-m) := by
    rw [pow_two,f,g];congr 1;ring
  have u : decay m*growth m = 1 := by rw [g,sub_self];simp [growth]
  have r : E l m = growth (l-m)+decay (l+m) := rfl
  have n : growth (-m) = decay m := by simp [growth,decay]
  have v : decay (-m) = growth m := by simp [growth,decay]
  simp only [weight,← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sub_self,zero_div,show ((l+m)+(l-m))/2=l by ring,show ((l-m)+(l+m))/2=l by ring,
    show ((l+m)-(l-m))/2=m by ring,show ((l-m)-(l+m))/2= -m by ring,
    show growth 0=1 by simp [growth], show decay 0=1 by simp [decay],one_mul,mul_one,
    f₁,g₁,n,v,u,g m l,f m l,add_comm m l,coeff,r,map_add,map_mul,conj_I,conj_ofReal]
  push_cast
  repeat' first | constructor | ring

/-- Four late-time Wightman powers in (3.10), each integrated over
both vertices and all four SK assignments; add the reverse orientation. -/
def projected (l m L : ℝ) (Z : ℂ) (p q : End) : Reg := fun e r =>
  let T := cis ((l-m)*L)*channel p p 1 (decay m^2) e r +
    cis ((l+m)*L)*channel q q (decay m^2) 1 e r +
    (cis (l*L)*Z)*channel q p (decay m) (decay m) e r +
    (cis (l*L)*conj Z)*channel p q (decay m) (decay m) e r
  T + conj T

lemma sum_re (E H x y t a b : ℝ) (Z : ℂ) :
    let c := (E:ℂ)+I*H
    let v := cis x*(c*a)+cis y*(conj c*b)+cis t*(c*Z)+cis t*conj (c*Z)
    v + conj v = ↑(2*a*(E*Real.cos x-H*Real.sin x) + 2*b*(E*Real.cos y+H*Real.sin y) +
      4*Real.cos t*(E*Z.re-H*Z.im) : ℝ) := by
  dsimp only
  apply Complex.ext <;>
    simp only [cis,ofReal_re,ofReal_im,add_re,add_im,mul_re,mul_im,I_re,I_im,conj_re,conj_im] <;> ring

lemma project_eval (l m L : ℝ) (Z : ℂ) (p q : End) (hp : p.w=l-m) (hq : q.w=l+m) :
    Evaluates (projected l m L Z p q) (↑(summed (E l m) (decay m)
      (normSq p.coeff) (normSq q.coeff) ((l-m)*L) ((l+m)*L) (l*L)
      (Z*q.coeff*conj p.coeff)):ℂ) := by
  have t := ((((channel_eval p p 1 (decay m^2)).scale (cis ((l-m)*L))).add
    ((channel_eval q q (decay m^2) 1).scale (cis ((l+m)*L)))).add
    ((channel_eval q p (decay m) (decay m)).scale (cis (l*L)*Z))).add
    ((channel_eval p q (decay m) (decay m)).scale (cis (l*L)*conj Z))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weight_eq l m
  rw [hp,hq,h₁,h₂,h₃,h₄,mul_conj,mul_conj] at t
  convert t.add t.bar using 1 <;> try rfl
  unfold summed
  rw [← sum_re]
  unfold coeff
  simp only [map_add,map_mul,starRingEnd_apply,star_star]
  ring

def line (α d l m y : ℝ) : End :=
  let h := conj (χ α l m)/α
  ⟨l+y,1+Clock.M d (ix l) (Δ y)+N d (ix l) (Δ y) h,-2*d*h⟩

lemma line_coeff (α d l m y : ℝ) (ha : α ≠ 0) (hy : y^2=m^2) :
    (line α d l m y).coeff = V d (ix l) (Δ y)*J (l+y) := by
  obtain ⟨hz,ht,hh,hd⟩ := dictionary α l m y ha hy
  rw [← vertex_eq d hz ht hh]
  simp only [line,End.coeff,Clock.vertex,C,hd,factor]
  ring

def exchange (α d l m L : ℝ) (X : ℂ) :=
  projected l m L ((2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))*X)
    (line α d l m (-m)) (line α d l m m)

lemma exchange_eval (α d l m L : ℝ) (X : ℂ) (ha : α ≠ 0) :
    Evaluates (exchange α d l m L X)
      (↑(clockSum l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m))):ℂ) := by
  unfold exchange
  have h := project_eval l m L ((2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))*X)
    (line α d l m (-m)) (line α d l m m) (by simp [line,sub_eq_add_neg]) rfl
  rw [line_coeff _ _ _ _ _ ha (neg_sq m),line_coeff _ _ _ _ _ ha rfl,← sub_eq_add_neg] at h
  convert h using 2
  unfold clockSum cross
  simp only [map_mul]
  congr 1
  ring
end Clock.InIn
