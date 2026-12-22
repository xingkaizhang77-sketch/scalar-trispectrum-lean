module
public import MWZ.ExchangeRealStrip
/-! Simultaneous removal of the two hard time boundaries and a
bound valid before and after their removal. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Window.Late MWZ.Tilt
variable {n : ℕ} {F : Times n → ℂ} {e s A B : ℝ} {p : Model}

lemma estimate {G : Split.Weight n} (u : Regular G) (i j : Fin n)
    {C : ℝ → ℝ} (hs : 0<s) (he : 0<e) (c : 0 ≤ A)
    (v : ∀ t : Times n, ‖switch e t‖ * C (Span.rad t) ≤ A / e^23)
    (y : ∀ L, 0<L → Major L p.m s (C L) G i j) :
    Controlled (A * size n * rate s e) (Tilt.compare p s e G i j) := by
  let Y := fun t => switch e t * delta p.m s G i j t
  have b : ∀ᵐ t ∂base allTime n, ‖Y t‖ ≤ (A / e^23 * s^2) * ‖Tilt.env t‖ := by
    filter_upwards [Tilt.support n] with t ht
    have u' (r : Fin n) : t r ∈ Ico (-Span.rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t r)),ht r⟩
    have hp : 0 ≤ majorant (Span.rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    unfold Y; rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (y _ (Span.pos t) t u') (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (v t) (sq_nonneg s))
      ((cap_bound t ht).trans (le_abs_self _)) hp (by positivity)
  have k : Integrable (fun t : Times n => (A / e^23 * s^2) * ‖Tilt.env t‖) (base allTime n) :=
    Tilt.env_int.norm.const_mul _
  have t : Integrable Y (base allTime n) :=
    k.mono' (meas (fun w => (delta_eq (e := e) (p := p) hs u i j w).1)) b
  refine (joint (fun w => (delta_eq hs u i j w).2) t (by positivity) b).mono ?_
  unfold Tilt.rate
  exact le_of_eq (by ring)
end MWZ.ExchangeReal
