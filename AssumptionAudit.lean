import Clock.Waveforms
import Clock.Dips
/-! Historical equivalence of two moment formulations. Section 6 now derives the response independently.
Run from scalar_chemical_potential/Lean with lake env lean ../AssumptionAudit.lean. -/
open Complex Filter
open scoped Topology
noncomputable section
namespace Clock.Audit
open Bulk

variable {l m p q r : ℝ} (L : Family l m p q r) (W : Wave)

/-- The earlier three-estimate condition. -/
def priorSaddle (l m r t u : ℝ) (H : Wave) : Prop :=
  ∃ (W : Wave) (R : Bulk.Family l m t u r) (T : Bulk.Family l m u r t)
      (U : Bulk.Family l m r t u),
    (∀ n : ℝ, 0 < n → InIn.Evaluates (InIn.quartic (n*l-n*m) r t u) (W n)) ∧
    Bulk.Localizes R W ∧ Bulk.Localizes T W ∧ Bulk.Localizes U W ∧
    (∀ n : ℝ, 0 < n → H n = -2*I*(Bulk.slopeValue R n+Bulk.slopeValue T n+Bulk.slopeValue U n))

private lemma change_denominator {V : Wave} (h : ∀ n : ℝ, 0 < n → W n = V n)
    (k : Localizes L W) : TwoMoments L V := by
  obtain ⟨e,x,_,u⟩ := k
  refine ⟨fun n hn => ⟨(e n hn).1,(e n hn).2.trans (h n hn)⟩,?_,?_⟩
  · apply x.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [h n hn]
  · apply u.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [h n hn]

/-- Applies directly to the hypothesis used by both section 6 theorems. -/
theorem saddle_iff (l m r t u : ℝ) (H : Wave) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1) :
    priorSaddle l m r t u H ↔ Paper.saddle l m r t u H := by
  let V : Wave := fun n => Q (n*l-n*m) r t u
  have ev (n : ℝ) (_ : 0 < n) : InIn.Evaluates (InIn.quartic (n*l-n*m) r t u) (V n) :=
    Paper.quartic_eval _ _ _ _ (ofReal_ne_zero.mpr hr.ne') (ofReal_ne_zero.mpr ht.ne')
      (ofReal_ne_zero.mpr hu.ne') (by exact_mod_cast hs)
  constructor
  · rintro ⟨W,R,T,U,hW,hR,hT,hU,hH⟩
    have e (n : ℝ) (hn : 0 < n) : W n = V n := Paper.unique (hW n hn) (ev n hn)
    exact ⟨R,T,U,change_denominator R W e hR,change_denominator T W e hT,
      change_denominator U W e hU,hH⟩
  · rintro ⟨R,T,U,hR,hT,hU,hH⟩
    have hw : ∀ᶠ n in atTop, V n ≠ 0 := by
      filter_upwards [(BD.q_limit _ (sub_pos.mpr hl) r t u).eventually
        (lt_mem_nhds (by positivity : 0 < 2*Real.pi*(l-m)^2))] with n hn
      intro e
      unfold V at e
      simp [mul_sub,e] at hn
    exact ⟨V,R,T,U,ev,
      (two_iff R V ht hu (by linarith) ar hm hl hw).mp hR,
      (two_iff T V hu hr (by linarith) at' hm hl hw).mp hT,
      (two_iff U V hr ht hs au hm hl hw).mp hU,hH⟩

end Clock.Audit
#print axioms Clock.Bulk.centered_iff_response
#print axioms Clock.Bulk.two_iff
#print axioms Clock.Audit.saddle_iff

#print axioms Clock.Bulk.SK.response_integral
#print axioms Clock.Paper.physical_coefficients

namespace Clock.Audit
open Paper

/-- A nonzero sign check on actual regulated integrals. Fix a hard equilateral
triangle at the common leading dip and sample at a crest of the cosine.
Increasing j makes the external leg arbitrarily soft before the n limit. -/
theorem negative_at_crest {α Λ : ℝ} (ha : α ≠ 0) (hΛ : 0 < Λ) (j : ℕ) :
    let P := Real.exp (δ 2 1 + (j+1 : ℝ)*(2*Real.pi))
    let k := 3/P
    TeX.collapsed (5/8) 2 1 = 0 ∧ TeX.squeezed (5/8) 2 1 = 0 ∧
    ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n →
      InIn.Evaluates (orientations (singleNorm α Λ 1 1 1 k)
        (physicalSingleAt α (5/8) (n*2) (n*1) (1/3) (1/3) (1/3) P)) (A n)) ∧
      ∀ᶠ n : ℕ in atTop, A n < 0 := by
  intro P k
  have hp : 0 < P := Real.exp_pos _
  have hk : 0 < k := div_pos (by norm_num) hp
  have hP : (1+1+1:ℝ)/k = P := by unfold k; field_simp; ring
  obtain ⟨h₁,h₂,_,hs⟩ := shared_dip (c := 5/8) (l := 2) (m := 1)
    (r := 1/3) (t := 1/3) (u := 1/3) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := (waveforms α Λ (5/8) 2 1 ha hΛ one_pos (by norm_num)).2.2
    1 1 1 k one_pos one_pos one_pos hk (by norm_num) (by norm_num) (by norm_num)
  rw [hP,show (1+1+1:ℝ) = 3 by norm_num] at he
  obtain ⟨A,ev,lim⟩ := he
  refine ⟨h₁,h₂,A,ev,?_⟩
  let C := (α^2/(4*Λ^4*1^2*1^2*1^2*k^3)) * (P^(-(3/2:ℝ)) *
    (Real.pi * Real.sqrt (2/1) / (2+1) * total (1-5/8) 2 1 (shape 2 1 (1/3) (1/3) (1/3))))
  have hn : C < 0 := by
    have h : total (1-5/8) 2 1 (shape 2 1 (1/3) (1/3) (1/3)) < 0 := by
      simpa only [TeX.singleSoft,total,shape,den,sub_sub_cancel] using hs
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) h))
  have hlim := lim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (neg_pos.mpr hn))] with n hn' h
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have arg : ((n:ℝ)*2-n*1)*Real.log P - δ (n*2) (n*1) =
      (↑(n*(j+1)):ℝ)*(2*Real.pi) := by
    have e : δ (n*2) (n*1) = n*δ 2 1 := by
      unfold δ
      rw [← mul_add (n:ℝ),mul_left_comm (2:ℝ) (n:ℝ),mul_div_mul_left _ _ hn₀.ne',
        mul_left_comm (2:ℝ) (n:ℝ),mul_div_mul_left _ _ hn₀.ne']
      ring
    unfold P
    rw [e,Real.log_exp]
    push_cast
    ring
  change (n:ℝ)^1 * (A n - _) < -C at h
  rw [match_single _ _ _ _ _ _ _ _ _ _ _ _ _ hn₀ one_pos (by norm_num),hP,arg,
    Real.cos_nat_mul_two_pi,mul_one,pow_one] at h
  apply neg_of_mul_neg_right _ hn₀.le
  rw [mul_sub,show ∀ a b : ℝ, (n:ℝ)*(a/n*b) = a*b by
    intros; field_simp] at h
  change (n:ℝ)*A n-C < -C at h
  linarith only [h]
end Clock.Audit
#print axioms Clock.Audit.negative_at_crest
