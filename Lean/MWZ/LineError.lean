module
public import MWZ.LineLimit
/-! Insert the physical soft line on a hard vertex. The gap bound holds
over the entire past, including times with k |η| large. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {n : ℕ} {p : Model} {P : Bool → Wave} (hp : Physical p P)
  {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G) (u : ∀ a, Uniform (G a))
  (a : Signs n) {e x k : ℝ} (he : 0<e) (hx : 0<x)

def err (p : Model) (P : Bool → Wave) (G : Weight n) (r : Fin n) (a : Signs n) (e k : ℝ)
    (y : Times n) := weighted e (Spectrum.raw G r 0 a) y *
      pref p * gap p.l p.m p.c (P (a r)) (k*y r)

include hp f u he hx
lemma err_meas (hk : 0<k) :
    AEStronglyMeasurable (err p P G r a e k) (Window.base (past (-x)) n) := by
  have g := Spectrum.integrable (moment_reg 0 r f a) ((u a).mul (Spectrum.power r 0)) he hx
  apply (g.aestronglyMeasurable.mul_const (pref p)).mul
  let h := fun y : Times n => gap p.l p.m p.c (P (a r)) (k*y r)
  have d : ContinuousOn h {y : Times n | k*y r < 0} :=
    (gap_cont p.l p.m p.c (hp.growth (a r)).1).comp
      (f := fun y : Times n => k*y r) (by fun_prop) fun _ t => t
  have z : ∀ᵐ y ∂Window.base (past (-x)) n, y ∈ {y : Times n | k*y r < 0} := by
    filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
    exact mul_neg_of_pos_of_neg hk ((mem_Iic.mp (hy r (mem_univ _))).trans_lt (neg_lt_zero.mpr hx))
  rw [← Measure.restrict_eq_self_of_ae_mem z]
  exact d.aestronglyMeasurable (by measurability)

theorem err_vanish :
    Tendsto (fun k => ∫ y, err p P G r a e k y ∂Window.base (past (-x)) n)
      (𝓝[>] 0) (𝓝 0) ∧ ∀ k : ℝ, 0<k →
        Integrable (err p P G r a e k) (Window.base (past (-x)) n) := by
  have g := Spectrum.integrable (moment_reg 0 r f a) ((u a).mul (Spectrum.power r 0)) he hx
  obtain ⟨C,d⟩ := gap_bound p.l p.m p.c (hp.growth (a r)) (hp.asymptote (a r))
  have v := (g.mul_const (pref p)).norm.mul_const C
  have b (k : ℝ) (hk : 0<k) : ∀ᵐ y ∂Window.base (past (-x)) n,
      ‖err p P G r a e k y‖ ≤ ‖weighted e (Spectrum.raw G r 0 a) y * pref p‖ * C := by
    filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
    rw [err,norm_mul]
    exact mul_le_mul_of_nonneg_left (d _ (mul_neg_of_pos_of_neg hk
      ((mem_Iic.mp (hy r (mem_univ _))).trans_lt (neg_lt_zero.mpr hx)))) (norm_nonneg _)
  refine ⟨?_,fun _ hk => v.mono' (err_meas hp r f u a he hx hk) (b _ hk)⟩
  rw [← integral_zero (μ := Window.base (past (-x)) n) (G := ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ v ?_
  · filter_upwards [self_mem_nhdsWithin] with k hk using err_meas hp r f u a he hx hk
  · filter_upwards [self_mem_nhdsWithin] with k hk using b k hk
  filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
  have j := (mem_Iic.mp (hy r (mem_univ _))).trans_lt (neg_lt_zero.mpr hx)
  have q : Tendsto (gap p.l p.m p.c (P (a r))) future (𝓝 0) := hp.asymptote (a r)
  simpa only [mul_zero,err,Function.comp_apply] using
    (q.comp (Mean.towards j)).const_mul (weighted e (Spectrum.raw G r 0 a) y * pref p)
end MWZ.External
