module
public import MWZ.RayCaps
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Exponential estimates measured from the final surface. Constants are uniform in both surfaces for -1 ≤ w.b < 0. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGrade
open MWZ.LogPlane MWZ.Window MWZ.Sector
open MWZ.Pure (budget height nn)

abbrev Entry := Pure.Entry
def Grade (f : Entry) (g : ℝ) : Prop :=
  ∀ d : ℝ, 0<d → ∃ C : ℝ, 0≤C ∧ ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b,
    ‖f w t‖ ≤ C * Real.exp ((g+d)*(w.b-t))

variable {r s A : ℝ} {f g : Entry}

lemma Grade.simple {C : ℝ} (hc : 0≤C)
    (h : ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b, ‖f w t‖ ≤ C * Real.exp (r*(w.b-t))) :
    Grade f r := by
  intro d hd
  refine ⟨C,hc,fun w hw t ht => (h w hw t ht).trans ?_⟩
  have i : 0≤w.b-t := sub_nonneg.mpr ht.2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) i)) hc

lemma Grade.flat {C : ℝ} (hc : 0≤C)
    (h : ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b, ‖f w t‖ ≤ C) :
    Grade f 0 := Grade.simple hc (by simpa using h)
lemma Grade.fixed (c : ℂ) : Grade (fun _ _ => c) 0 :=
  Grade.flat (norm_nonneg c) (fun _ _ _ _ => le_rfl)

lemma Grade.mul (hf : Grade f r) (hg : Grade g s) :
    Grade (fun w t => f w t*g w t) (r+s) := by
  intro d hd
  obtain ⟨C,c,z⟩ := hf _ (half_pos hd)
  obtain ⟨D,e,y⟩ := hg _ (half_pos hd)
  refine ⟨C*D,mul_nonneg c e,fun w hw t ht => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (z w hw t ht) (y w hw t ht) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact le_of_eq (by ring_nf)

lemma Grade.add (hf : Grade f r) (hg : Grade g r) :
    Grade (fun w t => f w t+g w t) r := by
  intro d hd
  obtain ⟨C,c,z⟩ := hf _ hd
  obtain ⟨D,e,y⟩ := hg _ hd
  refine ⟨C+D,add_nonneg c e,fun w hw t ht => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (z w hw t ht) (y w hw t ht))

lemma Grade.neg (hf : Grade f r) :
    Grade (fun w t => -f w t) r := by simpa using (Grade.fixed (-1)).mul hf
lemma Grade.sq (hf : Grade f 0) :
    Grade (fun w t => (f w t)^2) 0 := by simpa only [pow_two,zero_add] using hf.mul hf

lemma Grade.dominated (hf : Grade f r) (h : ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b, ‖g w t‖ ≤ ‖f w t‖) :
    Grade g r := by
  intro d hd
  obtain ⟨C,c,z⟩ := hf _ hd
  exact ⟨C,c,fun w hw t ht => (h w hw t ht).trans (z w hw t ht)⟩

lemma Grade.close (hf : Grade f r) (hr : r<0) :
    ∃ C : ℝ, 0≤C ∧ ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b, ‖f w t‖ ≤ C := by
  simpa using hf _ (neg_pos.mpr hr)

lemma clockSize : Grade (fun _ t => (t:ℂ)) 0 := by
  intro d hd
  refine ⟨Real.exp d/d,by positivity,fun w hw t ht => ?_⟩
  rw [norm_real,Real.norm_eq_abs,abs_of_neg (ht.2.trans_lt w.hb),zero_add,div_mul_eq_mul_div,
    ← Real.exp_add,le_div_iff₀ hd]
  apply le_trans _ (Real.exp_le_exp.mpr (show -t*d ≤ d+d*(w.b-t) by nlinarith))
  linarith [Real.add_one_le_exp (-t*d)]

lemma chargeGrade (θ k : ℝ) (hA : 0≤A) :
    Grade (fun w t => (budget w.b θ A k t:ℂ)) (k/2*θ) := by
  have u : Grade (fun _ t => (height A t:ℂ)) 0 := by
    have j := (Grade.fixed (A:ℂ)).mul ((Grade.fixed 1).add clockSize.sq)
    rw [zero_add] at j
    apply j.dominated
    intro w _ t ht
    have n := neg_pos.mpr (ht.2.trans_lt w.hb)
    have d : Ray.radiusPower (Real.log (-t)) ≤ 1+t^2 := by
      unfold Ray.radiusPower
      rcases le_total (Real.log (-t)) 0 with l|l
      · exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_right (sq_nonneg t))
      have i : Real.exp (2*Real.log (-t)) = t^2 := by
        rw [two_mul,Real.exp_add,Real.exp_log n];ring
      exact (Real.exp_le_exp.mpr (by linarith : 3/2*Real.log (-t)≤2*Real.log (-t))).trans
        (i.le.trans (le_add_of_nonneg_left zero_le_one))
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (nn hA t),← ofReal_pow,← ofReal_one,
      ← ofReal_add,← ofReal_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left d hA
  have g : Grade (fun w t => (Real.exp (k/2*θ*(w.b-t)):ℂ)) (k/2*θ) := by
    apply Grade.simple zero_le_one
    intro w _ t _
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  simpa only [budget,ofReal_mul,zero_add] using u.mul g

lemma Grade.pow {f : Entry} (hf : Grade f 0) (m : ℕ) :
    Grade (fun w t => (f w t)^m) 0 := by
  induction m with
  | zero => simpa using Grade.fixed 1
  | succ m ih => simpa only [pow_succ,zero_add] using ih.mul hf

lemma polynomial (M : ℕ) :
    Grade (fun _ t => (↑(1+|t|):ℂ)^M) 0 := by
  apply Grade.pow
  apply ((Grade.fixed (1:ℂ)).add (g:=fun _ t => (↑|t|:ℂ)) ?_).dominated
  · intro u _ t _
    simp
  apply clockSize.dominated
  intro u _ t _
  simp

end MWZ.ExchangeGrade
