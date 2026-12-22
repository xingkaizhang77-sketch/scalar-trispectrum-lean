module
public import Clock.Accuracy
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

lemma Evaluates.map {F : Reg} {x : ℂ} (h : Evaluates F x) (g : ℂ → ℂ) (hg : Continuous g) :
    Evaluates (fun e r => g (F e r)) (g x) := by
  obtain ⟨L,h1,h2⟩ := h
  exact ⟨g ∘ L,fun e he => (hg.tendsto _).comp (h1 e he),(hg.tendsto _).comp h2⟩

/-- The hard integral after scaling x by P, including the SK difference. -/
def quartic (w : ℝ) (r t u : ℂ) : Reg := fun e a =>
  (hard w (three r t u) (-I) e a - hard w (three r t u) I e a)/(r*t*u)

def trispectrum (α d l m y : ℝ) (g H r t u : ℂ) : Reg := fun e a =>
  softGraphs d (ix l) (Δ y) (conj (χ α l m)/α) g (quartic (l+y) r t u e a) H

def bispectrum (α d l m y : ℝ) (g : ℂ) : Reg := fun e r =>
  let p := line α d l m y
  ((1-(d:ℂ))*g*(-I))*(p.raw I e r - p.raw (-I) e r)

lemma soft (α d l m y : ℝ) (g H r t u : ℂ) (ha : α ≠ 0) (hy : y^2=m^2)
    (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hs : r+t+u=1) :
    Evaluates (trispectrum α d l m y g H r t u)
      (softResult d (ix l) (Δ y) g (Q (l+y) r t u) H) ∧
    Evaluates (bispectrum α d l m y g)
      ((1-(d:ℂ))*g*V d (ix l) (Δ y)*(sk (l+y)*J (l+y))) := by
  obtain ⟨hz,hn,hh,_⟩ := dictionary α l m y ha hy
  constructor
  · have e := (cubic (l+y) r t u hs hr ht hu).map (fun x => x/(r*t*u)) (by fun_prop)
    simp only [mul_div_cancel_left₀ _ (by simp [hr,ht,hu] : r*t*u ≠ 0)] at e
    rw [← soft_exact d g _ H hz hn hh]
    exact e.map (fun x => softGraphs d (ix l) (Δ y) (conj (χ α l m)/α) g x H)
      (by unfold softGraphs;fun_prop)
  · let p := line α d l m y
    have h := ((p.evaluate I (.inl rfl)).add
      ((p.evaluate (-I) (.inr rfl)).scale (-1))).scale ((1-(d:ℂ))*g*(-I))
    simp only [plusAns,minusAns,neg_one_mul,← sub_eq_add_neg] at h
    rw [show p.coeff = _ from line_coeff α d l m y ha hy] at h
    convert h using 1 <;> try rfl
    change _ = _ * (Complex.exp (angle (l+y))*_ - Complex.exp (-angle (l+y))*_)
    unfold sk angle
    rw [Complex.sinh]
    ring

/-- A Taylor remainder bound for the cubic shape polynomial after integration. -/
def shapeTerm (w : ℝ) (r t u : ℂ) :=
  (1/2:ℂ)+ix w+(1/r+1/t+1/u)+1/(s w*r*t*u)
lemma shape_error (w : ℝ) (hw : 0 < w) (r t u : ℂ) :
    ‖shapeTerm w r t u - ix w‖ ≤ ‖(1/2:ℂ)+(1/r+1/t+1/u)‖ +
      ‖1/(r*t*u)‖/w := by
  have h : w ≤ ‖s w‖ := by simpa [s,ix,abs_of_pos hw] using abs_im_le_norm (s w)
  rw [show shapeTerm w r t u - ix w = (1/2+(1/r+1/t+1/u))+(1/(r*t*u))/s w by
    unfold shapeTerm; simp only [div_eq_mul_inv,mul_inv]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_div (1/(r*t*u))]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (norm_nonneg _) hw h)
end Clock.InIn
