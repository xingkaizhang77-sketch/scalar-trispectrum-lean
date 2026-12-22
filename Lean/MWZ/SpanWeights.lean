module
public import MWZ.SpanGrowth
/-! Polynomial growth of the full later half, before damping. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
variable {n : ℕ} {b : ℝ} (p : Model) (q : Bool) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)

lemma vertex (v : Source) (a : Bool) (r : Fin n) :
    Growth b (fun y => ins p v a (y r)) := by
  have m (t : Times n) : ‖(t r : ℂ)‖ ≤ rad t := by rw [norm_real]; exact size t r
  have f (t : Times n) (x : Bool) (u v : Vec) :
      ‖fac x u v (t r)‖ ≤ ‖(if x then (scalar u v:ℂ) else 1)‖ * rad t^2 := by
    rw [fac,norm_mul,norm_neg,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (_:ℂ)) (m t) 2) (norm_nonneg (_:ℂ))
  unfold Growth
  simp only [signedNorm]
  rcases v with ⟨q,_|x,u,v⟩|⟨q,_|_⟩|_|⟨q⟩|⟨x,u,v⟩ <;>
    simp only [Window.factor,phase_size]
  · exact Growth.const _
  · simp only [norm_mul,phase_size]
    refine ⟨‖(1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2‖ * ‖(if x then (scalar u v:ℂ) else 1)‖,2,mul_nonneg (norm_nonneg (_:ℂ)) (norm_nonneg (_:ℂ)),?_⟩
    intro y _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (f y x u v) (norm_nonneg (_:ℂ))
  · exact Growth.const _
  · refine ⟨‖-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ)‖,1,norm_nonneg (_:ℂ),?_⟩
    intro y _
    rw [norm_mul,phase_size,norm_neg,pow_one]
    exact mul_le_mul_of_nonneg_left (m y) (norm_nonneg (_:ℂ))
  · refine ⟨‖-2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ)‖,1,norm_nonneg (_:ℂ),?_⟩
    intro y _
    rw [norm_mul,norm_neg,pow_one]
    exact mul_le_mul_of_nonneg_left (m y) (norm_nonneg (_:ℂ))
  · exact Growth.const _
  · refine ⟨‖(1-(p.c:ℂ))/(p.Λ:ℂ)^2‖ * ‖(if x then (scalar u v:ℂ) else 1)‖,2,mul_nonneg (norm_nonneg (_:ℂ)) (norm_nonneg (_:ℂ)),?_⟩
    intro y _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (f y x u v) (norm_nonneg (_:ℂ))

include hi hj
lemma direct_bound (hb : b < 0) (x : Option Bool) (a : Signs 1) :
    Growth b (Split.direct p i j q x a) :=
  (((Growth.const 2).mul (vertex p (.charged q x i j) (a 0) 0)).mul
    (light_leg hi hb 0 (timeFlag x) (a 0))).mul (light_leg hj hb 0 (timeFlag x) (a 0))

lemma mixed_bound (hb : b < 0) (x : Bool) (a : Signs 2) :
    Growth b (Split.mixed p i j q x a) :=
  ((((vertex p .current (a 0) 0).mul (vertex p (.mixing q x) (a 1) 1)).mul
    (light_leg hi hb 0 true (a 0))).mul (light_leg hj hb 1 x (a 1))).mul (propagator p hj hb a)
end MWZ.Span
