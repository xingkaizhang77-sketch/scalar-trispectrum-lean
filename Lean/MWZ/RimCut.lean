module
public import MWZ.RimWeight
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {n : ℕ} {x A : ℝ} {w W : Cutoffs}

structure Slab (w W : Cutoffs) (x : ℝ) : Prop where
  start : w.a = W.a
  before : -x ≤ w.b
  after : -x ≤ W.b
  small : x ≤ 1

lemma Slab.pos (z : Slab w W x) : 0<x := by linarith [z.before,w.hb]

lemma slab_est (z : Slab w W x) (a : 0≤A) (F : Times n → ℂ)
    (i : ∀ w, Integrable F (base (window w) n))
    (g : ∀ t : Times n, Tilt.neg t → ‖F t‖ ≤ A * Tilt.env t) :
    ‖(∫ t, F t ∂base (window w) n) - ∫ t, F t ∂base (window W) n‖ ≤
      A*x^((1:ℝ)/8)*size n := by
  let μ := base Tilt.allTime n
  let f (X : Cutoffs) := (box X n).indicator F
  have b (X : Cutoffs) : Integrable (f X) μ := by
    unfold f μ
    rw [integrable_indicator_iff (Span.box_ms X),
      IntegrableOn,Tilt.cut_eq]
    exact i X
  have v (X : Cutoffs) : (∫ t, f X t ∂μ) = ∫ t, F t ∂base (window X) n := by
    unfold f μ
    rw [integral_indicator (Span.box_ms X),Tilt.cut_eq]
  rw [← v w,← v W,← integral_sub (b w) (b W),size,← integral_const_mul]
  have u := z.pos
  apply norm_integral_le_of_norm_le (int_wrap.norm.const_mul _)
  filter_upwards [Tilt.support n] with t ht
  have m : ‖f w t - f W t‖ ≤ ‖F t‖ := by
    unfold f
    by_cases i₁ : t ∈ box w n <;> by_cases i₂ : t ∈ box W n <;> simp [i₁,i₂]
  by_cases j : ∃ j, -x ≤ t j
  · obtain ⟨j,l⟩ := j
    rw [mul_assoc]
    exact m.trans ((g _ ht).trans (mul_le_mul_of_nonneg_left (boundary z.small ht j l) a))
  push Not at j
  have h : t ∈ box w n ↔ t ∈ box W n := by
    simp only [box,Set.mem_pi,mem_univ,true_implies,Dyson.Chart.domain,Dyson.conformal,mem_Icc,z.start,
      fun i => (j i).le.trans z.before,fun i => (j i).le.trans z.after,and_true]
  have q : f w t = f W t := by unfold f; by_cases l : t ∈ box w n <;> simp [l,h.mp,← h]
  rw [q,sub_self,norm_zero];positivity

end MWZ.Rim
