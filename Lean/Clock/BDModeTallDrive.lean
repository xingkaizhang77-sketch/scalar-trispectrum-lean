module
public import Clock.BDModeTallBase
public import Clock.InitialAbelPlus
/-! Resolve the differentiated amplitude. If a shifted frequency can
vanish, at least one factor belongs to the opposite-frequency mode. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial.Tall
open InIn

variable {r m s d j a x ω : ℝ} {u du v dv f : Wave}

lemma gap (hr : 0 < r) (hs : s^2=1) (hd : d^2=1) (hx : r < x) :
    freqAt r s d x ≠ 0 := by
  intro h
  have e := congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp h)
  simp only [mul_pow,hs,hd,one_mul] at e
  nlinarith

private lemma sign_eq (hd : d^2=1) (hs : s^2=1) : d = s ∨ d = -s := by
  apply eq_or_eq_neg_of_sq_eq_sq
  exact hd.trans hs.symm

private lemma ordinary (b : bounded f) (h : ω ≠ 0) : Resid ω f := by
  obtain ⟨_,_,j⟩ := b
  have e := Resid.term (ω := ω) (ν := 0) (by simpa using h) (j 0 ⟨le_rfl,le_rfl⟩) 0
  simpa [ix] using e

private lemma drive (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (l : ℝ) (a : ℝ) (b : bounded f)
    (ok : ∀ j : ℝ, j^2=1 → ω+(a-j)*r ≠ 0 ∨ small (fun t => f t*demod r j u du t)) :
    Resid ω (fun t => phase a r t * (t:ℂ)^ix l * f t * H u t) := by
  have e (j : ℝ) (hj : j^2=1) :
      Resid ω (fun t => exp (I*↑((a-j)*r)*t)*(t:ℂ)^ix l * (f t * demod r j u du t)) := by
    obtain ⟨_,_,g⟩ := b.mul (demod_b hu bd hr hj)
    have k := g 0 ⟨le_rfl,le_rfl⟩
    rcases ok j hj with y|y
    · exact Resid.term y k l
    obtain ⟨_,_,z⟩ := y
    exact Resid.small (z 0 ⟨le_rfl,le_rfl⟩) (fun t ht =>
      (k t ht).2.1.continuousAt.continuousWithinAt) _ _
  apply ((e 1 (by norm_num)).add (e (-1) (by norm_num))).congr
  intro t _
  linear_combination -((t:ℂ)^ix l*f t)*resolve_H a r t u du

private lemma source_part (l : ℝ) (A B : ℂ)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hs : s^2=1) (hx : r < x) (hd : d^2=1) (ha : a^2=1) :
    Resid (freqAt r s d x) (fun t => phase a r t*(t:ℂ)^ix l *
      ((affine A B t*coeff a r t)*demod r d u du t) * H v t) := by
  have f := (affine_bound A B).mul (coeff_b a r)
  have b := f.mul (demod_b hu bd hr hd)
  apply drive hv bg hr l a b
  intro j hj
  rcases sign_eq hd hs with e|e
  · subst d
    exact .inr ((f.slow_mul (demod_s hu bd hr hs)).mul_fast (demod_b hv bg hr hj))
  rcases sign_eq hj hs with h|h
  · subst d j
    left
    rw [show freqAt r s (-s) x+(a-s)*r=freqAt r s (-a) x by unfold freqAt;ring]
    exact gap hr hs ((neg_sq a).trans ha) hx
  · subst j
    exact .inr (b.slow_mul (demod_s hv bg hr ((neg_sq s).trans hs)))

theorem part_drive (l : ℝ) (A B : ℂ)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hs : s^2=1) (hx : r < x) (hd : d^2=1) :
    Resid (freqAt r s d x) (fun t => (t:ℂ)^2 * deriv (part l r d A B u du v) t) := by
  have c : bounded (fun t => C l r v (-t) 0) :=
    FastFamily.of_bound ((past_limit l hv bg hm).isBigO_one ℝ)
      (time_rate l hv bg hm le_rfl) (C_regular l hv bg hm)
  let d₀ := (d:ℂ)*extra m/(2*I*r)
  have g := ordinary (f := fun t => -B*demod r d u du t*C l r v (-t) 0)
    (((fixed (-B)).mul (demod_b hu bd hr hd)).mul c) (gap hr hs hd hx)
  have j := drive hu bd hr 0 d (f := fun t => affine A B t*d₀*C l r v (-t) 0) (ω := freqAt r s d x)
    (((affine_bound A B).mul (fixed d₀)).mul c) (by
      intro j hj
      left
      rw [show freqAt r s d x+(d-j)*r = freqAt r s j x by unfold freqAt;ring]
      exact gap hr hs hj hx)
  have p := source_part l A B hu bd hv bg hr hs hx hd (show (-1:ℝ)^2=1 by norm_num)
  have q := source_part l A B hu bd hv bg hr hs hx hd (show (1:ℝ)^2=1 by norm_num)
  apply ((g.add j).add (p.add q)).congr
  intro t ht
  have h := zero_lt_one.trans_le ht
  have n := ofReal_ne_zero.mpr h.ne'
  have a : HasDerivAt (affine A B) (-B/(t:ℂ)^2) t := by
    apply (((hasDerivAt_const t B).div (dreal t) n).const_add A).congr_deriv
    ring
  have k := (a.mul (demod_deriv hu hr hd h)).mul (time_deriv l hv bg hm h le_rfl)
  rw [(show HasDerivAt (part l r d A B u du v) _ t from k).deriv]
  simp only [Pi.mul_apply,d₀,show ix 0 = 0 by simp [ix],cpow_zero,mul_one]
  have z : phase d r t = exp (I*r*d*t) := rfl
  rw [z]
  have eq := source_eq l r t v h
  generalize phase (-1) r t = M at eq ⊢
  generalize phase 1 r t = N at eq ⊢
  generalize (t:ℂ)^ix l = P at eq ⊢
  generalize affine A B t = U
  generalize demod r d u du t = V
  generalize C l r v (-t) 0 = W
  linear_combination (norm := (field_simp; ring)) -(U*V)*eq

end Clock.Bulk.SK.Initial.Tall
