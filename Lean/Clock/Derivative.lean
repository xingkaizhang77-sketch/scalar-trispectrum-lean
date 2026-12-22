module
public import Clock.SoftTime
/-! The two terms in the square brackets of (3.35), normalized by iα.
In x=-kη the cosmic time derivative is -x ∂x. -/
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

lemma light (z : ℂ) (x : ℝ) :
    -(x:ℂ)*deriv (fun y : ℝ => (1+z*y)*Complex.exp (-(z*y))) x =
    (z*x)^2*Complex.exp (-(z*x)) := by
  have h := (Clock.dreal x).const_mul z
  have v := ((h.const_add 1).mul h.neg.cexp).deriv
  simp only [Pi.mul_def,Pi.neg_def] at v
  rw [v]
  ring

def dotTime (l m : ℝ) (z : ℂ) :=
  ∫ x in Ioi (0:ℝ), (z*x)^2*integrand (a l) m z x

lemma shifted (l m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    dotTime l m z = z^(-a l)*moment (a l+2) m := by
  have hn : z ≠ 0 := ne_of_apply_ne re hz.ne'
  have e : dotTime l m z = z^2*∫ x in Ioi (0:ℝ), integrand (a l+2) m z x := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [integrand,ker,InIn.M,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    rw [show a l+2-1=a l-1+2 by ring,cpow_add _ _ (ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'),
      cpow_ofNat]
    ring
  rw [e,tilted (by norm_num [a,ix] : 0 < (a l+2).re) m hz,neg_add,cpow_add _ _ hn,
    cpow_neg z 2,cpow_ofNat]
  field_simp

def dotCoupling (α d l m : ℝ) := -2*(d:ℂ)*l*χ α l m/(I*α)

lemma dot_eq (α d l m : ℝ) (ha : α ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    dotCoupling α d l m * dotTime l m z = -(d:ℂ)*extended (a l) m z := by
  have e : denom (a l) m = (m:ℂ)^2+9/4-l^2+3*ix l := by
    unfold denom a
    linear_combination phase_sq l
  rw [dotCoupling,χ,shifted l m hz,extended,cont,e,
    show 2*a l+3 = -2*ix l by unfold a;ring]
  have h := bg_ne l m
  field_simp [ofReal_ne_zero.mpr ha,I_ne_zero]
  unfold ix
  ring_nf
  simp [I_sq]

def dotBranch (α d l m : ℝ) (j : ℂ) (ε : ℝ) :=
  Complex.exp (j*Real.pi/4)/(2*S)*(dotCoupling α d l m * dotTime l m (InIn.tilt j ε))

def dotSK (α d l m y ε : ℝ) :=
  conj (late (-y))*dotBranch α d l m (-I) ε - late y*dotBranch α d l m I ε

lemma derivative_mixing (α d l m y : ℝ) (ha : α ≠ 0) (hl : 0 < l) :
    Tendsto (dotSK α d l m y) (𝓝[>] 0) (𝓝 (-(d:ℂ)*g l m y)) := by
  apply ((soft_eval l m y hl).const_mul (-(d:ℂ))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := mem_Ioi.mp hε
  unfold dotSK softSK dotBranch branch
  rw [dot_eq α d l m ha (by simpa [InIn.tilt] using h : 0 < (InIn.tilt (-I) ε).re),
    dot_eq α d l m ha (by simpa [InIn.tilt] using h : 0 < (InIn.tilt I ε).re)]
  ring

open InIn
def both (α d l m y ε : ℝ) := softSK l m y ε + dotSK α d l m y ε

def diagramD (α d l m y : ℝ) (r t u : ℂ) : Reg := fun ε a =>
  both α d l m y ε * quartic (l+y) r t u ε a

def squeezed (α d l m y : ℝ) : Reg := fun ε a =>
  let p := line α d l m y
  (both α d l m y ε*(-I))*(p.raw I ε a - p.raw (-I) ε a)

lemma both_eval (α d l m y : ℝ) (ha : α ≠ 0) (hl : 0 < l) :
    Evaluates (fun ε _ => both α d l m y ε) ((1-(d:ℂ))*g l m y) := by
  have p := (soft_eval l m y hl).add (derivative_mixing α d l m y ha hl)
  rw [show g l m y + -(d:ℂ)*g l m y = (1-(d:ℂ))*g l m y by ring] at p
  exact ⟨_,fun _ _ => tendsto_const_nhds,p⟩

lemma squeezed_eval (α d l m y : ℝ) (ha : α ≠ 0) (hl : 0 < l) (hy : y^2=m^2) :
    Evaluates (squeezed α d l m y)
      ((1-(d:ℂ))*g l m y*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y))) := by
  have h := both_eval α d l m y ha hl
  let v := line α d l m y
  have e := ((v.evaluate I (.inl rfl)).add
    ((v.evaluate (-I) (.inr rfl)).scale (-1))).scale (-I)
  simp only [plusAns,minusAns,neg_one_mul,← sub_eq_add_neg] at e
  rw [show v.coeff = _ from line_coeff α d l m y ha hy] at e
  convert h.mul e using 1
  · funext ε a
    simp only [squeezed,v]
    ring
  · change _ = _ * (-I * (Complex.exp (angle (l+y))*_ - Complex.exp (-angle (l+y))*_))
    unfold Clock.sk angle
    rw [Complex.sinh]
    ring

lemma projected (α d l m y : ℝ) (H r t u : ℂ) (ha : α ≠ 0) (hl : 0 < l)
    (hy : y^2=m^2) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hs : r+t+u=1) :
    Evaluates (diagramD α d l m y r t u)
      ((1-(d:ℂ))*g l m y*Q (l+y) r t u) ∧
    Evaluates (fun ε => trispectrum α d l m y (softSK l m y ε) H r t u ε)
      (softResult d (ix l) (Δ y) (g l m y) (Q (l+y) r t u) H) ∧
    Evaluates (squeezed α d l m y)
      ((1-(d:ℂ))*g l m y*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y))) := by
  have h := both_eval α d l m y ha hl
  refine ⟨?_,(joined α d l m y H r t u ha hl hy hr ht hu hs).1,squeezed_eval α d l m y ha hl hy⟩
  · have e := (InIn.cubic (l+y) r t u hs hr ht hu).map (fun x => x/(r*t*u)) (by fun_prop)
    simp only [mul_div_cancel_left₀ _ (by simp [hr,ht,hu] : r*t*u ≠ 0)] at e
    exact h.mul e
end Clock.BD
