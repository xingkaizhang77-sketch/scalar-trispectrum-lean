module
public import Clock.UniformFutureFlux
/-! Explicit uniform smallness of the future flux. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private lemma light_small (s : ℂ) (hs : s^2=1) (N : ℂ)
    {x y b : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hb : y*|b| ≤ 1) :
    let f := light x s N hs
    ‖f.f b - N‖ ≤ ‖N‖*3*y^2*|b|^2 ∧ ‖(b:ℂ)*f.v b‖ ≤ ‖N‖*y^2*|b|^2 := by
  intro f
  let z := I*x*(s*b)
  have q : ‖s‖=1 := by rcases sq_eq_one_iff.mp hs with e|e <;> simp [e]
  have r : ‖z‖ = x*|b| := by simp [z,q,abs_of_nonneg hx]
  have a := mul_le_mul_of_nonneg_right hy (abs_nonneg b)
  have h : ‖z‖ ≤ 1 := r.le.trans (a.trans hb)
  have c : x^2 ≤ y^2 := pow_le_pow_left₀ hx hy _
  constructor
  · rw [show f.f b - N = N*(exp (-z)*(1+z)-1) by simp only [f,light,plane,z]; ring_nf,
      norm_mul]
    apply (mul_le_mul_of_nonneg_left (Taylor z h) (norm_nonneg _)).trans
    rw [r,mul_pow,← mul_assoc,← mul_assoc]
    gcongr
  · have n : ‖plane x s N b‖=‖N‖ := by
      rcases sq_eq_one_iff.mp hs with e|e <;> simp [plane,Complex.norm_exp,e]
    simp only [f,light,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg hx,n]
    calc
      _ = ‖N‖*x^2*|b|^2 := by ring
      _ ≤ _ := by gcongr

private def factor (p q : ℝ) := 6*‖extNorm p*extNorm q‖*(p+q)^2
private theorem pair_small {p q x b : ℝ} (hx : 0 ≤ x) (hy : x ≤ p+q)
    (hb : (p+q)*|b| ≤ 1) :
    ‖pairValue p q x b‖ ≤ factor p q*|b|^2 ∧
    ‖pairSlope p q x b‖ ≤ factor p q*|b|^2 := by
  let N := extNorm p*extNorm q
  let F := light x 1 N (by norm_num)
  let G := light x (-1) N (by norm_num)
  obtain ⟨f,g⟩ := light_small 1 (by norm_num) N hx hy hb
  obtain ⟨i,j⟩ := light_small (-1) (by norm_num) N hx hy hb
  unfold factor
  constructor
  · rw [show pairValue p q x b = F.f b-N-(G.f b-N) from (sub_sub_sub_cancel_right _ _ _).symm]
    exact ((norm_sub_le _ _).trans (add_le_add f i)).trans (by unfold N; exact le_of_eq (by ring))
  · rw [pairSlope,mul_sub]
    apply ((norm_sub_le _ _).trans (add_le_add g j)).trans
    unfold N
    linarith [show 0 ≤ ‖extNorm p*extNorm q‖*(p+q)^2*|b|^2 by positivity]

theorem upper_bound (l p q : ℝ) {r m : ℝ} (V : Vacuum r m) (hm : m ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Cutoffs, c.a ≤ c.b → -1 ≤ c.b → (p+q)*|c.b| ≤ 1 →
      ∀ x ∈ Icc r (p+q), ‖upperSurface l p q V.kernel x c‖ ≤ K*‖power (Δ m) c.b/c.b‖ := by
  obtain ⟨B,hB,h⟩ := junction_uniform l V hm
  let D := ‖8*((p:ℂ)*q*r)^2‖
  let K := D*(B*(‖Δ m‖*factor p q+factor p q)+B*factor p q)
  have f : 0 ≤ factor p q := by unfold factor; positivity
  refine ⟨K,by unfold K D; positivity,?_⟩
  intro c ab h1 h2 x hx
  obtain ⟨u,v⟩ := h c.a c.b ab h1 c.hb
  obtain ⟨a,d⟩ := pair_small (V.pos.le.trans hx.1) hx.2 h2
  rw [upper_eq,norm_mul,norm_mul (power (Δ m) c.b/(c.b:ℂ)^3)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _) |>.trans
    (show D*(‖power (Δ m) c.b/(c.b:ℂ)^3‖*
        (B*(‖Δ m‖*(factor p q*|c.b|^2)+factor p q*|c.b|^2)+B*(factor p q*|c.b|^2))) ≤
      K*‖power (Δ m) c.b/c.b‖ from by
        unfold K
        rw [norm_div,norm_div,norm_pow,norm_real,Real.norm_eq_abs]
        have ne := abs_ne_zero.mpr c.hb.ne
        exact le_of_eq (by field_simp))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul (momentumAt _ _ _ _)]
  apply add_le_add
  · apply mul_le_mul u _ (norm_nonneg _) hB
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a (norm_nonneg _)) d
  · exact mul_le_mul v a (norm_nonneg _) hB
end Clock.Bulk.SK
